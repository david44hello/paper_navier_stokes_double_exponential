# Two Exponentials Suffice to Bound 3D Navier–Stokes Speed in Terms of the Critical Lebesgue Norm

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/MDZGX.RCMCJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25683350  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25675590

## Abstract

We consider the unforced incompressible Navier–Stokes equations on ℝ³ with viscosity one. If the velocity u of a classical solution satisfies ‖u(s)‖_{L³} ≤ A for 0 ≤ s ≤ t, where A ≥ 2, we prove that √t ‖u(t)‖_{L∞} ≤ exp(exp(C A^C)) with an absolute constant C. This removes one exponential from Tao's bound for the same solutions. A double exponential was known before under axial symmetry or with spatial weights. The same bound holds in the interior of a space-time cylinder, using only a bound on the spatial L³ norm of the velocity uniform in time on a larger cylinder. No bound on the pressure is needed. Suppose now that a classical solution breaks down at a first singular time T. Then, for some absolute constants θ, β > 0, the integral of |u|³/(log log(e^e + |u|))^θ over ℝ³ is not bounded by any constant multiple of (log log(1/(T − t)))^β as t → T. Near a singular point, one whole-space measurement of the kinetic energy carried at high speed at an earlier time determines a lower bound for the energy in an annulus around the point, at all times close to T and, for the weak L² trace, at T. The number of singular points at time T is at most a constant times the cube of the lower limit of the weak L³ norm as t → T. The proof of the speed bound finds a box in which the flow is regular. It moves from one exceptional unit cube to the next so that one coordinate increases at every move, and then it propagates vorticity through the box with a weight that is convex in time.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_navier_stokes_double_exponential/tree/main/lean

## Contents

- `paper/navier_stokes_double_exponential_v2.pdf`: the paper (v2, 19 pages).
- `paper/navier_stokes_double_exponential_v2.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
