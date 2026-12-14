#!/usr/bin/env python3
"""
Independent Read-Only Exact Verifier for 7 Hadamard Maximal Determinant Lower Bounds
Orders n = 81, 89, 93, 97, 105, 109, 117 (n = 4k + 1).

Zero external dependencies (Python 3 standard library only).
Performs:
  1. SHA-256 verification of all 7 witness files against witnesses/SHA256SUMS.
  2. Exact {-1, +1} domain check, Hadamard orthogonality N * N^T = m * I_m,
     canonical 3-normalization check, and exact excess nu(N).
  3. Explicit construction of the n x n sign matrix Gamma(N) (Orrick-Solomon Thm 3.1).
  4. Exact fraction-free Bareiss integer determinant of Gamma(N) in arbitrary-precision
     Python int, asserting |det(Gamma(N))| == 2^m * mu * k^(2k-1) with mu = (2m + nu)/4.
  5. Exact Barba ratio D / B_n, Orrick (2003-2005) improvement, and Kounias-Farmakis /
     Best bordered-Hadamard barrier comparison.
"""

from __future__ import annotations

import hashlib
import math
import os
import sys
from pathlib import Path
from typing import List, Optional, Tuple


# (n, m, k, nu, mu, orrick_mu_exact, orrick_d01_sci, sigma_kf, filename)
CASES: List[Tuple[int, int, int, int, int, Optional[int], Optional[float], int, str]] = [
    (81,  80,  20,  656, 204, 196,  None,             704, "N_80_nu656.txt"),
    (89,  88,  22,  728, 226, 220,  None,             812, "N_88_nu728.txt"),
    (93,  92,  23,  788, 243, 239,  None,             872, "N_92_nu788.txt"),
    (97,  96,  24,  864, 264, 256,  None,             932, "N_96_nu864.txt"),
    (105, 104, 26,  952, 290, None, 3.847437473e74,  1056, "N_104_nu952.txt"),
    (109, 108, 27, 1044, 315, None, 1.877483842e78,  1116, "N_108_nu1044.txt"),
    (117, 116, 29, 1108, 335, None, 7.231499425e85,  1244, "N_116_nu1108.txt"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums(witness_dir: Path) -> None:
    sums_path = witness_dir / "SHA256SUMS"
    if not sums_path.is_file():
        raise FileNotFoundError(f"Missing checksum file: {sums_path}")
    expected = {}
    for line in sums_path.read_text(encoding="ascii").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, fname = line.split()
        expected[fname] = digest
    for _, _, _, _, _, _, _, _, fname in CASES:
        if fname not in expected:
            raise AssertionError(f"{fname} missing from SHA256SUMS")
        got = sha256_file(witness_dir / fname)
        if got != expected[fname]:
            raise AssertionError(
                f"SHA-256 mismatch for {fname}: got {got}, expected {expected[fname]}"
            )
    print(f"[OK] SHA-256 checksums verified for all {len(CASES)} witness files.")


def load_matrix(path: Path, m: int) -> List[List[int]]:
    tokens = path.read_text(encoding="ascii").split()
    if len(tokens) != m * m:
        raise ValueError(f"{path.name}: expected {m*m} entries, got {len(tokens)}")
    vals = [int(t) for t in tokens]
    for idx, v in enumerate(vals):
        if v not in (-1, 1):
            raise ValueError(f"{path.name}: invalid entry {v} at flat index {idx}")
    return [vals[i * m : (i + 1) * m] for i in range(m)]


def verify_hadamard_and_3norm(N: List[List[int]], m: int, expected_nu: int) -> int:
    k = m // 4
    # 1. Exact Hadamard orthogonality N * N^T = m * I_m
    for i in range(m):
        ri = N[i]
        for j in range(i, m):
            rj = N[j]
            dot = sum(a * b for a, b in zip(ri, rj))
            want = m if i == j else 0
            if dot != want:
                raise AssertionError(f"Orthogonality failed at ({i}, {j}): got {dot}, want {want}")

    # 2. Exact canonical 3-normalization on first 3 rows
    for c in range(m):
        e0 = 1 if c < 2 * k else -1
        e1 = 1 if (c < k or (2 * k <= c < 3 * k)) else -1
        e2 = 1 if (c < k or c >= 3 * k) else -1
        if N[0][c] != e0 or N[1][c] != e1 or N[2][c] != e2:
            raise AssertionError(
                f"3-normalization failed at col {c}: got ({N[0][c]}, {N[1][c]}, {N[2][c]}), "
                f"expected ({e0}, {e1}, {e2})"
            )

    # 3. Exact excess
    nu = sum(sum(row) for row in N)
    if nu != expected_nu:
        raise AssertionError(f"Excess mismatch: got {nu}, expected {expected_nu}")
    return nu


def build_gamma(N: List[List[int]], m: int) -> List[List[int]]:
    k = m // 4
    n = m + 1
    G = [[0] * n for _ in range(n)]
    G[0][0] = 1
    for c in range(m):
        G[0][c + 1] = -1
        G[c + 1][0] = 1
    for i in range(m):
        for j in range(m):
            v = -N[i][j] if j < k else N[i][j]
            if i < 3 and j < k:
                v = 1
            G[i + 1][j + 1] = v
    # Sanity check that every entry of Gamma(N) is in {-1, +1}
    for i in range(n):
        for j in range(n):
            if G[i][j] not in (-1, 1):
                raise AssertionError(f"Gamma entry ({i},{j}) = {G[i][j]} not in {{-1, +1}}")
    return G


def det_bareiss_exact(M: List[List[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant in Python arbitrary-precision int."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                num = pivot * row_i[j] - aik * row_k[j]
                q, rem = divmod(num, prev_pivot)
                if rem != 0:
                    raise RuntimeError(f"Non-exact Bareiss division at step k={k}, ({i},{j})")
                row_i[j] = q
            row_i[k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    witness_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else (repo_root / "witnesses")

    print("=" * 102)
    print("  INDEPENDENT PYTHON EXACT VERIFIER (SHA-256 + ORTHOGONALITY + 3-NORM + BAREISS INTEGER DET)")
    print("=" * 102)
    verify_sha256sums(witness_dir)
    print("")
    print(
        f"{'n':>3} {'m':>3} {'k':>2} {'nu':>5} {'mu':>4} {'m+nu':>5} {'KF':>5} "
        f"{'m*sqrt(m)':>9} {'D/B_n':>9} {'Gain vs Orrick':>15} {'Bareiss Exact':>14}"
    )
    print("-" * 102)

    for n, m, k, expected_nu, expected_mu, orrick_mu, orrick_sci, sig_kf, fname in CASES:
        N = load_matrix(witness_dir / fname, m)
        nu = verify_hadamard_and_3norm(N, m, expected_nu)
        if (2 * m + nu) % 4 != 0:
            raise AssertionError(f"2m + nu not divisible by 4 at n={n}")
        mu = (2 * m + nu) // 4
        if mu != expected_mu:
            raise AssertionError(f"mu mismatch at n={n}: got {mu}, expected {expected_mu}")

        G = build_gamma(N, m)
        abs_det = abs(det_bareiss_exact(G))
        d01_expected = mu * (k ** (2 * k - 1))
        dpm1_expected = (1 << m) * d01_expected
        if abs_det != dpm1_expected:
            raise AssertionError(
                f"Bareiss determinant mismatch at n={n}: got {abs_det}, expected {dpm1_expected}"
            )

        r_barba = mu / (k * math.sqrt(2 * n - 1))
        best_bound = m * math.sqrt(m)
        if orrick_mu is not None:
            gain_pct = (mu / orrick_mu - 1.0) * 100.0
        else:
            assert orrick_sci is not None
            gain_pct = (d01_expected / orrick_sci - 1.0) * 100.0

        print(
            f"{n:3d} {m:3d} {k:2d} {nu:5d} {mu:4d} {m + nu:5d} {sig_kf:5d} "
            f"{best_bound:9.2f} {r_barba:9.6f} {f'+{gain_pct:.2f}%':>15} {'PASS (exact)':>14}"
        )

    print("-" * 102)
    print("ALL 7 WITNESSES INDEPENDENTLY VERIFIED BY EXACT BAREISS INTEGER ELIMINATION (0 ERRORS).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
