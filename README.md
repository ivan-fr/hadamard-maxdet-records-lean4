# New Lower Bounds for the Hadamard Maximal Determinant Problem at Orders $n \equiv 1 \pmod{4}$ with End-to-End Formal Verification in Lean 4

[![CI Verification](https://github.com/ivan-fr/hadamard-maxdet-records-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/hadamard-maxdet-records-lean4/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

This repository contains seven explicit $3$-normalized Hadamard witness matrices of orders $m \in \{80, 88, 92, 96, 104, 108, 116\}$ establishing **seven new constructive lower bounds** for the Hadamard maximal determinant problem at orders $n = m + 1 \in \{81, 89, 93, 97, 105, 109, 117\}$, together with:

1. **Zero-gap end-to-end formal verification in Lean 4.36.0 + Mathlib** (`lean/HadamardMaxDet/EndToEnd.lean`), proving Orrick–Solomon Theorem 3.1 via a $2 \times 2$ block Schur complement, proving the soundness of a $64$-bit SWAR popcount bitmatrix checker, and certifying all seven existential determinant theorems purely in the kernel (`0 sorry`, `0 native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
2. **Independent Python 3 exact verifier** (`verifiers/verify_exact.py`, standard library only) checking SHA-256 digests, orthogonality, $3$-normalization, excess, and exact fraction-free Bareiss integer determinants of $\Gamma(N_m)$.
3. **Independent C99 verifier** (`verifiers/verify_c99.c`, `-O3 -std=c99 -Wall -Wextra -Werror`) verifying orthogonality, $3$-normalization, excess, and $|\det \Gamma(N_m)|$ modulo 10 distinct 31-bit primes ($> 309$-bit CRT modulus).
4. **Publication-grade preprint** (`paper/main.tex`, `paper/main.pdf`) with four vector figures.

---

## Summary of Certified Results

For each order $n = 4k + 1$ ($m = 4k$), the Orrick–Solomon Theorem 3.1 matrix $\Gamma(N_m) \in \{-1, +1\}^{n \times n}$ satisfies
$$|\det \Gamma(N_m)| = 2^{4k}\,\mu\,k^{2k-1}, \qquad D(\Gamma(N_m)) = \frac{|\det \Gamma(N_m)|}{2^{4k}} = \mu\,k^{2k-1}, \qquad \mu = \frac{2m + \nu(N_m)}{4},$$
and Barba's upper bound is $B_n = \sqrt{2n - 1}\,k^{2k}$ (ratio $R_B = D/B_n = \mu / (k\sqrt{2n-1})$).

| $n$ | $m$ | $k$ | $\nu(N_m)$ | $\nu_m^*$ (ceiling) | $\mu$ | $D(\Gamma(N_m))$ | Orrick (2003–2005) | Gain | $R_B = D/B_n$ | $m+\nu$ vs. KF $\sigma_m^*$ / Best $m\sqrt{m}$ |
|---:|---:|---:|---:|---:|---:|---|---|---:|---:|---|
| **81** | 80 | 20 | 656 | 672 | 204 | $204 \cdot 20^{39}$ | $196 \cdot 20^{39}$ | **+4.08%** | 0.803873 | $736 > 704$ (KF) & $> 715.54$ (**Best**) |
| **89** | 88 | 22 | 728 | 776 | 226 | $226 \cdot 22^{43}$ | $220 \cdot 22^{43}$ | **+2.73%** | 0.772145 | $816 > 812$ (KF) |
| **93** | 92 | 23 | 788 | 796 | 243 | $243 \cdot 23^{45}$ | $239 \cdot 23^{45}$ | **+1.67%** | 0.776770 | $880 > 872$ (KF), gap 8 to $\nu_{92}^*$ |
| **97** | 96 | 24 | 864 | 880 | 264 | $264 \cdot 24^{47}$ | $256 \cdot 24^{47}$ | **+3.12%** | 0.791797 | $960 > 932$ (KF) & $> 940.60$ (**Best**) |
| **105** | 104 | 26 | 952 | 984 | 290 | $290 \cdot 26^{51}$ | $3.8474 \times 10^{74}$ | **+9.87%** | 0.771528 | $1056 = 1056$ (KF) |
| **109** | 108 | 27 | **1044** | **1044** | **315** | $315 \cdot 27^{53}$ | $1.8775 \times 10^{78}$ | **+22.18%** | 0.791985 | $1152 > 1116$ (KF) & $> 1122.37$ (**Best**); **exact $\nu_{108}^*$ optimum** |
| **117** | 116 | 29 | 1108 | 1180 | 335 | $335 \cdot 29^{57}$ | $7.2315 \times 10^{85}$ | **+5.32%** | 0.756779 | $1224$ |

### Highlights
- **Exact optimality within the $3$-normalized class at $n = 109$:** We prove a discrete-convexity upper bound $\nu_m^*$ on the excess of any $3$-normalized Hadamard matrix of order $m = 4k$ (`paper/main.tex`, Proposition 2.2). Our witness `witnesses/N_108_nu1044.txt` attains $\nu(N_{108}) = 1044 = \nu_{108}^*$ with row-sum spectrum $\{0^3, 4^{27}, 12^{78}\}$, proving $\mu = 315$ is optimal among all Orrick–Solomon Theorem 3.1 constructions of order $109$.
- **Surpassing Best's bordered-Hadamard barrier:** At $n = 81, 97, 109$, the effective excess $m + \nu$ strictly exceeds $m\sqrt{m}$, proving that these matrices outperform every bordered Hadamard matrix of their respective orders.

---

## Quick Verification

### 1. SHA-256 Checksums & Exact Python Bareiss Verifier (stdlib only)
```bash
(cd witnesses && shasum -a 256 -c SHA256SUMS)
python3 verifiers/verify_exact.py
```

### 2. Standalone C99 10-Prime 310-Bit CRT Verifier
```bash
cc -O3 -std=c99 -Wall -Wextra -Werror verifiers/verify_c99.c -o verify_c99
./verify_c99 witnesses
```

### 3. Pure-Kernel Lean 4 + Mathlib Proof & Axiom Audit
```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected Lean 4 axiom audit output: all nine audited theorems (`orrick_solomon_int_abs_det`, `exists_pm1_det_of_checkWitness`, and `exists_record_n81` through `exists_record_n117`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Repository Structure

```text
hadamard-maxdet-records-lean4/
├── witnesses/
│   ├── N_80_nu656.txt          # 3-normalized Hadamard witness (m=80, n=81)
│   ├── N_88_nu728.txt          # 3-normalized Hadamard witness (m=88, n=89)
│   ├── N_92_nu788.txt          # 3-normalized Hadamard witness (m=92, n=93)
│   ├── N_96_nu864.txt          # 3-normalized Hadamard witness (m=96, n=97)
│   ├── N_104_nu952.txt         # 3-normalized Hadamard witness (m=104, n=105)
│   ├── N_108_nu1044.txt        # Optimal 3-normalized witness (m=108, n=109)
│   ├── N_116_nu1108.txt        # 3-normalized Hadamard witness (m=116, n=117)
│   └── SHA256SUMS              # Cryptographic hashes of all 7 witnesses
├── verifiers/
│   ├── verify_exact.py         # Zero-dep Python exact Bareiss integer verifier
│   └── verify_c99.c            # Standalone C99 10-prime 310-bit CRT verifier
├── lean/
│   ├── lean-toolchain          # leanprover/lean4:v4.36.0
│   ├── lakefile.toml           # Mathlib v4.36.0 manifest
│   ├── HadamardMaxDet.lean     # Root library import
│   ├── CheckAxioms.lean        # Strict axiom audit script
│   └── HadamardMaxDet/
│       └── EndToEnd.lean       # Complete Schur proof + SWAR bitmatrix verifier
├── paper/
│   ├── main.tex                # Publication-grade LaTeX preprint (pure ASCII)
│   ├── main.pdf                # Compiled PDF preprint
│   └── figures/                # 4 vector PDF figures
├── .github/workflows/ci.yml    # Automated CI: Python, C99, Lean 4, Paper
├── CITATION.cff
├── LICENSE
└── README.md
```

---

## Citation

See [`CITATION.cff`](CITATION.cff) or cite:

```bibtex
@misc{Besevic2026HadamardMaxDet,
  author       = {Be\v{s}evi\'{c}, Ivan},
  title        = {New Lower Bounds for the Hadamard Maximal Determinant Problem at Orders $n \equiv 1 \pmod{4}$ with End-to-End Formal Verification in Lean 4},
  year         = {2026},
  howpublished = {\url{https://github.com/ivan-fr/hadamard-maxdet-records-lean4}}
}
```
