# Sharp Microcausality Bounds for Squared Dispersion Relations with Branched Roots

**Paper:** [paper/main.pdf](paper/main.pdf) (43 pp.) · **Verifiers:** Python 3 stdlib + 50-digit Arb + Auxiliary Lean `v4.36.0` (`0 sorry`) · **License:** MIT

This archive establishes sharp Taylor-coefficient bounds for real-symmetric holomorphic squared dispersion relations $`\omega^2(k) \in \mathcal{F}_{\omega^2}(\mu)`$ obeying $`\lvert \operatorname{Im}\omega(k) \rvert \le \lvert \operatorname{Im} k \rvert`$ on $`\lvert k \rvert < \tilde{R}`$, allowing square-root branch points of $`\omega(k)`$. It proves the exact gapless all-order floor, full quartic and $`(\tilde{a}_4, \tilde{a}_6)`$ bodies, and gapped kinetic-slope and quartic bounds.

![Exact gapless quartic envelope and causal-radius tightening](assets/overview.png)
**Figure 1** ([paper/main.pdf](paper/main.pdf)): (a) Exact gapless quartic envelope $`A_{\min}(c_s) \le \tilde{a}_4 \le A_{\max}(c_s)`$ vs. Creminelli–Mancini–McBlain (`arXiv:2611.17407`) and physical models; (b) causal-radius tightening ($`5.47\times`$ at the sub-Hubble inflation benchmark $`c_s = 0.021`$) and branch-point separation.

## Main Results

| Result | Summary | Reference |
|---|---|---|
| **All-order gapless floor** | For every $`f \in \mathcal{F}_{\omega^2}(0)`$, sound speed $`c_s \in [0,1]`$, and integer $`n \ge 2`$, $`\tilde{a}_{2n} \ge -\frac{8}{\pi^2}`$, uniquely attained by the single-valued branch $`\omega_n(k) = \frac{2}{\pi}\frac{1-k^2}{k}\arctan(k^n)`$. | Thm. 3.1 |
| **Gapless quartic envelope** | Sharp bounds $`A_{\min}(c_s) \le \tilde{a}_4 \le A_{\max}(c_s)`$ with global supporting line $`\tilde{a}_4 \le \frac{64}{9\pi^2} - \frac{2}{5}c_s^2`$ and strict separation $`\mathcal{F}_{\omega^2}(0) \supsetneq \overline{\operatorname{conv}}(\mathcal{S}(0))`$. | Thms. 4.1–4.3 |
| **Inflationary $`c_s = 0.021`$ tightening** | At $`c_s = 0.021`$ ($`\tilde{\alpha}_4 < 0`$), $`4.85\times`$ of the total $`5.47\times`$ tightening over `arXiv:2611.17407` Eq. (2.73) comes from real-axis positivity $`-(2c_s + c_s^2)`$, with Thm. 4.1 adding $`1.13\times`$ and proving zero branched-root relaxation. | Thm. 4.1, §4 |
| **Joint $`(\tilde{a}_4, \tilde{a}_6)`$ bodies & $`\tilde{a}_6`$ window** | Real-analytic parametrization of the full convex body $`\mathcal{K}_2(c_s)`$ with corner transitions at $`c_{\mathrm{top}}^{\mathrm{crit}} \approx 0.24425508`$ and $`c_{\mathrm{bot}}^{\mathrm{crit}} \approx 0.92138200`$, plus universal sharp interval $`-\frac{8}{\pi^2} \le \tilde{a}_6 \le \tilde{a}_6^* \approx 0.80495242`$. | Thms. 5.1–5.4, Prop. 5.2 |
| **Gapped kinetic-slope & quartic bounds** | For $`\mu = m/\tilde{R} > 0`$, sharp window $`-\frac{16}{3\pi}\mu \le c_g^2 \le C_g^{\max}(\mu)`$, supporting plane $`\tilde{a}_4 \le \frac{64}{9\pi^2} - \frac{2}{5}c_g^2 + \frac{192}{175}\mu^2`$, and small-$`\mu`$ depressed-cubic pinch $`-\frac{3}{4}C_0^{4/3}\mu^{2/3}`$. | Thms. 6.1–6.2, App. A.2 |

The sharp gapless quartic envelope is given in closed parametric form by:

```math
A_{\min}(c_s) = -\frac{4 c_s}{\pi}\sin\alpha\,(1 - \cos\alpha) \quad \Bigl(\alpha - \sin\alpha = \frac{\pi}{2}(1 - c_s)\Bigr), \qquad A_{\max}(c_s) = \frac{8 c_s \cot\gamma}{\pi} - 2 c_s^2 \cot^2\gamma.
```

See [THEOREM_MAP.json](THEOREM_MAP.json) for the complete mapping from every numbered theorem, lemma, and proposition to its proof scope, certified constants, auxiliary Lean declarations, and figures.

## Quick Start / Reproduce

Requires Python 3 (standard library only for `verify.py`), optional `python-flint` + `mpmath` for `certify_arb.py`, and `elan` / Lean `v4.36.0` for `lean/`.

```bash
# 1. Verify archive checksums
sha256sum -c SHA256SUMS.txt

# 2. Run zero-dependency Python 3 verifier and 45-case negative-control suite
python3 -B -O verify.py
python3 -B -O test_verify_negative.py

# 3. (Optional, requires python-flint & mpmath) Re-run 50-digit Arb/Acb certification
python3 certify_arb.py

# 4. Build auxiliary zero-dependency Lean v4.36.0 package & axiom gate
cd lean && lake build
```

Expected outcome (recorded in [BUILD_RECEIPT.log](BUILD_RECEIPT.log)): `verify.py` and all 45 fault-injection tests in `test_verify_negative.py` pass under `-B -O`; `lake build` passes the compile-time axiom gate across all 61 designated targets and 371 declarations with `0 sorry` and `0 native_decide`.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figs/*.pdf` — 43-page manuscript and 4 vector PDF figures.
- `assets/overview.png` — Preview rendering of Figure 1 (`paper/figs/fig1_gapless_a4_and_uv.pdf`).
- `lean/` — Auxiliary zero-dependency Lean `v4.36.0` package `MicrocausalityBound` (`OrderedField`, `ParabolaCore`, `DualCertificates`, `GappedAnd2DBounds`, `AxiomAudit`).
- `verify.py`, `test_verify_negative.py` — Pure-stdlib Python 3 verifier and 45-case negative-control suite (`-B -O`-safe).
- `certify_arb.py`, `certs/microcausality_flagship_verified.json` — 50-digit `flint.arb`/`acb` certifier and archived 22-decimal-place outward-rounded enclosures for 18 constants.
- `THEOREM_MAP.json`, `BUILD_RECEIPT.log`, `MANIFEST.json`, `SHA256SUMS.txt` — Theorem map, build receipt, inventory, and checksums.

## Verification Scope & Trust Boundary

- **Proved classically on paper (NOT formalized in Lean):** All Hardy-space $`H^1(\mathbb{D}) / H^p(\mathbb{D})`$ complex analysis, Schwarz reconstructions, disc-algebra reciprocal bounds, Cauchy-transform zero classification, Theorem 3.1, five-stratum topological coverage, corner-slope convergence, monotone-likelihood-ratio uniqueness, concavity of $`\tilde{a}_6^*`$, and elliptic/cubic asymptotics.
- **Auxiliary Lean `v4.36.0` package (`MicrocausalityBound`):** Machine-checks polymorphic ordered-field algebra over `LinOrdField` (instantiated by `RatQ`), pointwise parabola convexity/tangent inequalities, self-inversive boundary-modulus/Taylor/residue-sign identities, conditional scalar dual-reduction steps (`*_algebraic_step`), and rational benchmark inequalities under strictly `[propext, Classical.choice, Quot.sound]`.
- **Numerical & interval certification (`verify.py`, `certify_arb.py`):** Reproduces all numerical tables, dual contour checks, SOCP cross-checks, and 50-digit outward-rounded 22-dp interval enclosures for 18 benchmark constants. Full boundary details live in [THEOREM_MAP.json](THEOREM_MAP.json).

## Citation & Provenance

```bibtex
@misc{whetstone2026microcausality,
  author = {Whetstone Math},
  title  = {Sharp Microcausality Bounds for Squared Dispersion Relations with Branched Roots},
  year   = {2026},
  month  = dec,
  note   = {Companion archive microcausality-inflation-v5; contact: whetstone@outside-context.dev}
}
```

**Authorship and AI Assistance:** This manuscript, together with its proofs, numerical verifications, and auxiliary Lean 4 scripts, was produced with AI-assisted mathematical research workflows; cited arXiv identifiers were verified against primary records, numerical tables and dual identities are reproduced by the accompanying scripts, and all analytic proofs are presented in full for independent mathematical review.

Released under the MIT License.
