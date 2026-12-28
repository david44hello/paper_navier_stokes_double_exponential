# Two Exponentials Suffice to Bound 3D Navier–Stokes Speed in Terms of the Critical Lebesgue Norm

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/MDZGX.RCMCJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25703548  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25675590  
**Hexagon Math:** https://hexagonmath.org/2612.09240

## Abstract

We study smooth solutions of the unforced 3D Navier–Stokes equations at unit viscosity whose velocity u, Riesz-transform pressure, and derivatives lie in L²(ℝ³) uniformly on compact time intervals. If ‖u(s)‖_{L³} ≤ A on [0, t] (A ≥ 2), then t^{(1+j)/2} ‖∇^j u(t)‖_{L∞} ≤ exp(exp(C_j A^{C_j})) for every j ≥ 0, with C_j depending only on j. This removes one exponential from Tao's bound for general unweighted L³ flows, whereas two exponentials were known only under axial symmetry or in spatially weighted critical L^q spaces (q > 3). For smooth local solutions, the same bound holds for r ‖u‖_{L∞} on B_r(x) × [s − r², s] from a uniform L³ bound A ≥ 2 on B_{4r}(x) × [s − 4r², s], with no pressure norm. At a finite first singular time T, a double-logarithmic Orlicz L³ integral exceeds any multiple of (log log(1/(T − t)))^β along a sequence t_n ↑ T for an absolute β > 0 (globally, and locally near any interior singular point for flows smooth before T and locally suitable with locally L^{3/2} pressure up to T), settling in the limit-superior sense and sharpening by one logarithm Tao's Orlicz conjecture. For these global flows on ℝ³ × [0, T), we also quantify single-slice annular energy persistence up to the weak L² trace at T and bound the singular-point count at T by C lim inf_{t ↑ T} ‖u(t)‖_{L^{3,∞}}³ for an absolute C.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_navier_stokes_double_exponential/tree/main/lean

## Contents

- `paper/navier_stokes_double_exponential_v3.pdf`: the paper (v3, 24 pages).
- `paper/navier_stokes_double_exponential_v3.tex`: its LaTeX source.
- `paper/figures/fig1_speed_bounds.pdf, paper/figures/fig2_singular_count.pdf, paper/figures/fig3_slab_mechanism.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `prior/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `prior/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (193 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 10:03:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981824** (`2026-12-27 10:42:58 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 04:50:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 10:40:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981826** (`2026-12-27 11:03:56 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_double_exponential/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 03:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981932** (`2026-12-28 03:48:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
