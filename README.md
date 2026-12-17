# `microcausality-inflation-v4`

Reproducible companion archive for **Sharp Microcausality Bounds for Squared Dispersion Relations with Branched Roots** (Whetstone Math, `whetstone@outside-context.dev`).

This archive accompanies the revised manuscript establishing sharp Taylor-coefficient bounds for real-symmetric holomorphic squared dispersion relations $\omega^2(k) \in \mathcal{F}_{\omega^2}(\mu)$ obeying the necessary dispersion-level microcausality inequality $|\operatorname{Im}\omega(k)| \le |\operatorname{Im} k|$ on $|k| < \tilde{R}$ (allowing square-root branch points of $\omega(k)$ inside the disc), positioned relative to Creminelli, Mancini, and McBlain (`arXiv:2611.17407`), Pajer and Salehian (`arXiv:2611.38176`), Serantes (`arXiv:2612.02945`), Creminelli, Longo, Salehian, and Zahed (`arXiv:2512.10843`), Gavassino, Disconzi, and Noronha (`arXiv:2307.05987`), Hoult and Kovtun (`arXiv:2309.11703`), Hoult (`arXiv:2512.24819`), Gavassino (`arXiv:2607.10148`), Withers (`arXiv:1803.08058`), and Grozdanov, Kovtun, Starinets, and Tadić (`arXiv:1904.01018`), as well as the classical $H^1$/nonlinear-Riemann–Hilbert/parabolic-domain literature (Duren Ch. 8, Macintyre–Rogosinski, Khavinson, Rogosinski–Shapiro, de Leeuw–Rudin, Wegert, Helton–Merino, Rogosinski 1932/1943, Goodman, Ma–Minda, Rønning, and Byrd–Friedman).

## Main Results

1. **Gapless Quartic Envelope $A_{\min}(c_s) \le \tilde{a}_4 \le A_{\max}(c_s)$ and Branch-Point Separation:**
   - Sharp lower bound $A_{\min}(c_s) = -\frac{4 c_s}{\pi}\sin\alpha(1-\cos\alpha)$ ($\alpha - \sin\alpha = \frac{\pi}{2}(1-c_s)$), attained uniquely on $(0,1)$ by $h_- = V_\alpha^2$, with global minimum $-\frac{8}{\pi^2} = -p_{\mathrm{R}}'(0)$ at $c_{s,4}^* = \frac{2}{\pi}$, small-$c_s$ pinch $-C_0 c_s$ ($C_0 \approx 1.574923$, a $1.13\times$ radius sharpening over the elementary real-axis positivity bound $-(2c_s+c_s^2)$ and $5.47\times$ over CMM Eq. (2.73) at $c_s = 0.021$), and exact identity $A_{\min}(c_s) \equiv 2 c_s a_3^{\min}(c_s)$.
   - Sharp upper bound $A_{\max}(c_s) = \frac{8 c_s \cot\gamma}{\pi} - 2 c_s^2\cot^2\gamma$, global supporting line $\tilde{a}_4 \le \frac{64}{9\pi^2} - \frac{2}{5}c_s^2$, universal window $[-\frac{8}{\pi^2}, \frac{64}{9\pi^2}]$, and strict separation $\mathcal{F}_{\omega^2}(0) \supsetneq \overline{\operatorname{conv}}(\mathcal{S}(0))$.
2. **Joint Gapless $(\tilde{a}_4, \tilde{a}_6)$ Coefficient Bodies, Universal $\tilde{a}_6$ Interval, and All-Order Lower Bound:**
   - Complete real-analytically parametrized bottom arc $(t+b)(1+bt)W_{b,\beta}^2$ and top arc $Q_{\xi,q}(t)W_{\xi,q,\alpha}^2$ ($(\xi,q) \in \Omega_{\mathrm{top}}$), with five-stratum topological coverage, corner slope convergence, and separate characterization of the degenerate endpoint bodies $\mathcal{K}_2(0), \mathcal{K}_2(1)$.
   - Unique corner-to-interior transitions at $c_{\mathrm{top}}^{\mathrm{crit}} \approx 0.24425508$ and $c_{\mathrm{bot}}^{\mathrm{crit}} \approx 0.92138200$, and sharp universal interval $-\frac{8}{\pi^2} \le \tilde{a}_6 \le \tilde{a}_6^* \approx 0.80495242$ proved via concavity together with an inline rational certificate and 3D corner normal-cone uniqueness dual.
   - **All-order universal gapless lower bound (Theorem 4.5):** $\tilde{a}_{2n} \ge -\frac{8}{\pi^2}$ for every integer $n \ge 2$, uniquely attained in $\mathcal{F}_{\omega^2}(0)$ by the single-valued dispersion $\omega_n(k) = \frac{2}{\pi}\frac{1-k^2}{k}\arctan(k^n) \in \mathcal{F}_\omega$.
3. **Gapped Kinetic-Slope and Quartic Bounds ($\mu = m/\tilde{R} > 0$):**
   - Sharp kinetic-slope window $-\frac{16}{3\pi}\mu \le c_g^2 \le C_g^{\max}(\mu)$ for all $\mu \ge 0$, where $C_g^{\max}(\mu) = 4\mu[J(\lambda) - \lambda J'(\lambda)]$ recovers $1 + \mu^2$ at $b = 0$, obeys $C_g^{\max}(\mu) = \frac{16}{3\pi}\mu + \frac{64}{\pi e^2}\mu e^{-\pi\mu} + O(\mu^2 e^{-2\pi\mu})$ as $\mu \to \infty$, and exhibits $R_C(f_+^{\mathrm{gap}}) = 1 < R_T(f_+^{\mathrm{gap}})$.
   - Global supporting plane $\tilde{a}_4 \le \frac{64}{9\pi^2} - \frac{2}{5}c_g^2 + \frac{192}{175}\mu^2$, complete gapped quartic boundaries, and the small-$\mu$ depressed-cubic pinch $\tilde{a}_4^{\min}(0, \mu) = -\frac{3}{4}C_0^{4/3}\mu^{2/3} + O(\mu^{4/3})$.

## Archive Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figs/*.pdf` — Revised manuscript and 4 vector PDF figures.
- `lean/` — Standalone zero-dependency Lean `v4.36.0` package (`MicrocausalityBound`, 5 modules, 61 audit targets / 371 declarations, `0 sorry`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
- `certify_arb.py` — 50-digit `flint.arb`/`acb` interval-arithmetic certification script generating outward-rounded 22-decimal-place brackets.
- `certs/microcausality_flagship_verified.json` — Archived interval enclosures, exact tables, dual consistency checks, and SOCP cross-checks.
- `THEOREM_MAP.json` — Machine-readable map linking every numbered theorem, lemma, and proposition in `paper/main.pdf` to its Lean declarations, verifier checks, certified constants, and figures.
- `verify.py` — Zero-dependency Python 3 stdlib verifier (safe under `python3 -B -O`).
- `test_verify_negative.py` — 44-case negative-control perturbation suite.
- `BUILD_RECEIPT.log` — Isolated Lean `v4.36.0` build and `Lean.collectAxioms` gate output.
- `MANIFEST.json` — Machine-readable archive manifest (relative paths only).
- `SHA256SUMS.txt` — SHA-256 checksums of all files in the bundle.

## Independent Verification

```bash
# 1. Verify archive integrity
sha256sum -c SHA256SUMS.txt

# 2. Run zero-dependency Python 3 stdlib verifier & 44-case negative-control suite
python3 -B -O verify.py
python3 -B -O test_verify_negative.py

# 3. (Optional, requires python-flint & mpmath) Re-run 50-digit Arb/Acb certification
python3 certify_arb.py

# 4. Clean isolated Lean v4.36.0 build & compile-time axiom gate
cd lean && lake build
```

## Verification Boundary

- **Checked in Lean `v4.36.0` (`MicrocausalityBound`):** Polymorphic ordered-field algebraic identities (over `LinOrdField`, instantiated by `RatQ`), pointwise parabola equivalence/convexity/dilation/tangent inequalities, self-inversive boundary-modulus identities, Taylor expansions, pole cancellations, scalar residue signs, conditional dual reductions, universal $\tilde{a}_6$ cancellations, Legendre strictness, depressed-cubic equivalence, and kernel-`decide` integer/rational benchmark brackets.
- **Proved classically in `paper/main.tex`:** All complex-analytic Hardy-space $H^1(\mathbb{D})$/$H^p(\mathbb{D})$ proofs, Schwarz integral reconstructions, disc-algebra reciprocal bounds, Cauchy-transform zero classification, five-stratum topological coverage, corner slope convergence, monotone-likelihood-ratio uniqueness, concavity proof of $\tilde{a}_6^*$, and elliptic/Legendre asymptotics.
