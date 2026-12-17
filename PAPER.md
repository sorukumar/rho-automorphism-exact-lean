# Exact Non-Asymptotic Quotient Pollard-ρ, Cyclotomic Fruitless-Cycle Obstructions, and Automorphism-GGM Lower Bounds for Elliptic Curves

**Author:** Saurabh Kumar ([ORCID 0009-0004-7944-3492](https://orcid.org/0009-0004-7944-3492))  
**Date:** December 2026  
**Repository:** [`sorukumar/rho-automorphism-exact-lean`](https://github.com/sorukumar/rho-automorphism-exact-lean)  
**Artifact:** Machine-checked Lean 4 (`v4.35.0` + Mathlib) formalization (10 unconditional theorems, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Abstract

Concrete security parameter selection for elliptic-curve cryptography (`secp256k1`, `Curve25519`, `NIST P-256/384/521`, `BLS12-381`, `BN254`, `Pallas`, `Vesta`) relies on tight, non-asymptotic bounds comparing the best known classical discrete-logarithm search—Pollard-$\rho$ over the automorphism quotient $G / \Lambda$ for $|\Lambda| = m \in \{1, 2, 4, 6\}$—against generic-group lower bounds. Even in light of landmark machine-checked subexponential ECDLP constructions such as `kzoacn/math` (`ec-dlog-lean-v1`), whose external-kernel-verified $L_q(1/2, c)$ Turing machine carries a hard constant lower bound $c \ge 18$ (multitape) / $c \ge 36$ (single-tape) pushing crossover past $18{,}000$ bits, automorphism Pollard-$\rho$ remains the governing concrete classical baseline at 253–521 bits.

We present a complete, sorry-free Lean 4 formalization of ten unconditional theorems establishing both sides of this concrete security envelope and resolving the algebraic structure of quotient-walk fruitless cycles:
1. **Automorphism Quotient Cardinality** (Theorem 1, formalizing Wiener–Zuccherato 1998 and Gallant–Lambert–Vanstone 2000): free action of $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ on nonzero elements, exact quotient cardinality $1 + (r - 1)/m$ via Burnside's lemma, and cyclic existence for every $m \mid (r - 1)$.
2. **Exact Finite-$N$ Birthday Survival & Ramanujan $Q(N)$ Sandwich** (Theorems 2–3, original): exact factorial identity, two-sided finite-$N$ exponential survival bounds, and the unconditional Gaussian sandwich $\sqrt{\pi N / 2} - 1 \le Q(N) \le \sqrt{\pi N / 2} + 1$ for every $N \ge 1$—proved via the exact Ramanujan–Gamma integral $1 + Q(N) = \int_0^\infty e^{-x}(1 + x/N)^N dx \ge \int_0^\infty e^{-x^2/(2N)} dx$—yielding $\sqrt{\pi r / (2m)} \le 1 + Q(N_q) \le \sqrt{\pi r / (2m)} + 2 + \sqrt{\pi / 2}$.
3. **Exact Useful-Collision Probability** (Theorem 4, original): explicit finite bijections over $(\mathbb{Z}/r\mathbb{Z})^4$ proving exactly $m r (r - 1)^2$ useful collisions out of $m r^2 (r - 1)$ nonzero quotient collisions, ratio $1 - 1/r$.
4. **Affine Walk Unrolling & Universal Cyclotomic Fruitless-Cycle Obstruction Theorem** (Theorems 5–6, original): exact iff characterization of universal fruitless $L$-cycles over any commutative ring $R$; complete classification in $\mathbb{Z}$ ($m = 2$), $\mathbb{Z}[i]$ (`GaussianInt`, $m = 4$), and Eisenstein $\mathbb{Z}[\omega]$ ($m = 6$) establishing uniqueness of $(-1, -1)$ at $L = 2$ with canonical-closure probability $P_2 = \frac{1}{mk}$, **impossibility of all odd lengths $L$** for $m \in \{2, 4\}$ via $\mathbb{Z} \to \mathbb{F}_2$ and $\mathbb{Z}[i]/(1 + i) \cong \mathbb{F}_2$, the exact two $L = 3$ cycles $(\omega, \omega, \omega)$ and $(\omega^2, \omega^2, \omega^2)$ for $m = 6$ with canonical-closure probability $P_3 = \frac{1}{18 k^2}$, and a universal primitive 4-cycle witness $(1, -1, 1, -1)$ on $(j_0, j_1, j_0, j_1)$ escaping 2-cycle lookahead.
5. **Naive Survival Obstruction, Sharp Doubling-Escape Threshold, and Positive-Twist Tradeoff** (Theorems 7–8, original): exponential survival collapse $(1 - \frac{1}{mk})^L \le \exp(-L/(mk))$ forcing $k \ge \frac{L}{m \log(1/\varepsilon)}$; sharp doubling-escape thresholds $r > 13$ ($m \in \{2, 6\}$) and $r > 17$ ($m = 4$) with an explicit sharpness witness $U = \langle 4 \rangle \le (\mathbb{Z}/17\mathbb{Z})^\times$; and positive-twist all-length immunity in $\mathbb{Z}$ paired with its strict $\sqrt{m}$ cost penalty.
6. **Automorphism-Enhanced Shoup GGM Lower Bound & Nine-Curve Synthesis** (Theorems 9–10, original): generalizing Shoup (1997) to an order-$m$ orbit oracle yields $\Pr[\text{bad}] \le \frac{m\binom{q}{2} + q + 1}{r}$ and query floor $q \ge \sqrt{(r - 2)/m}$ at $\varepsilon = 1/2$ for $m \ge 2$, matching the quotient birthday expectation within the universal tight ratio $\sqrt{\pi / 2} \in (1.25, 1.26)$ ($0.3257$ bits) across all nine deployed curves.

---

## 1. Cryptographic Motivation and Context

Deployed elliptic-curve cryptosystems rely on cyclic prime-order subgroups $G \cong (\mathbb{Z}/r\mathbb{Z}, +)$ of bit length $253 \le \lceil \log_2 r \rceil \le 521$. Every elliptic curve admits the order-2 negation automorphism $P \mapsto -P$ ($m = 2$), while curves with $j$-invariant $0$—notably Bitcoin's `secp256k1`, Zcash/Ethereum's `BLS12-381`, Ethereum's `BN254`, and the Pasta cycle `Pallas`/`Vesta`—carry an efficiently computable order-3 complex multiplication endomorphism $\psi(x, y) = (\beta x, y)$ generating an order-6 automorphism subgroup $\Lambda = \langle -\psi \rangle \le \operatorname{Aut}(G) \cong (\mathbb{Z}/r\mathbb{Z})^\times$ ($m = 6$, via $6 \mid r - 1$). Curves with $j$-invariant $1728$ ($y^2 = x^3 + ax$, $4 \mid r - 1$) similarly admit an order-4 automorphism subgroup isomorphic to $\mu_4 \subset \mathbb{Z}[i]$ ($m = 4$).

Classic security analyses of equivalence-class Pollard-$\rho$ search (Pollard 1978; Wiener–Zuccherato 1998; Gallant–Lambert–Vanstone 2000; Bos–Kleinjung–Lenstra 2010) and generic-group lower bounds (Shoup 1997) are typically stated asymptotically ($\Theta(\sqrt{r / m})$) or empirically for a single automorphism order (e.g., $m = 2$). Meanwhile, recent formal verification milestones (`kzoacn/math`, `ec-dlog-lean-v1`) proved a genuine, external-kernel-checked deterministic $L_q(1/2, c)$ Turing machine for general ECDLP, but with an existential constant bounded below by $c \ge 18$ (multitape) and $c \ge 36$ (single-tape), placing its crossover against Pollard-$\rho$ above $18{,}357$–$84{,}879$ bits. Establishing **exact, non-asymptotic, machine-checked upper and lower bounds** for order-$m$ automorphism Pollard-$\rho$ therefore directly anchors concrete classical security margins for deployed 256–521 bit financial and zero-knowledge infrastructure.

---

## 2. Automorphism Quotient Geometry and Exact Finite-$N$ Birthday Theory (Theorems 1–4)

### Theorem 1 (`RhoAutomorphismExact.automorphism_quotient_card`)
*Formalizes Wiener–Zuccherato (SAC 1998) and Gallant–Lambert–Vanstone (2000).*

Let $r$ be prime (`Fact (Nat.Prime r)`) and $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ a subgroup of order $m = |\Lambda|$. Then:
1. $0 < m$ and $m \mid (r - 1)$ (by Lagrange's theorem on $|(\mathbb{Z}/r\mathbb{Z})^\times| = r - 1$).
2. $\Lambda$ fixes $0$ and acts freely on $(\mathbb{Z}/r\mathbb{Z}) \setminus \{0\}$: for any $u \in \Lambda$ and $x \neq 0$, $u \cdot x = x \implies u = 1$.
3. By Burnside's lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`), $\sum_{u \in \Lambda} |\operatorname{Fix}(u)| = r + (m - 1) \cdot 1 = m + (r - 1)$, giving the exact quotient cardinality
   $$|(\mathbb{Z}/r\mathbb{Z}) / \Lambda| = 1 + \frac{r - 1}{m}, \qquad m \cdot \big(|(\mathbb{Z}/r\mathbb{Z}) / \Lambda| - 1\big) = r - 1.$$
4. Conversely, because $(\mathbb{Z}/r\mathbb{Z})^\times$ is cyclic (`IsCyclic`), for every $m' > 0$ with $m' \mid (r - 1)$ there exists a subgroup $\Lambda' \le (\mathbb{Z}/r\mathbb{Z})^\times$ with $|\Lambda'| = m'$.

### Theorem 2 (`RhoAutomorphismExact.birthday_survival_exact_and_bounds`)
*Original exact non-asymptotic finite-$N$ birthday survival bounds.*

For $N \ge 1$ and $0 \le t \le N$, define the $t$-draw distinctness survival product
$$S(N, t) := \prod_{i=0}^{t-1} \left(1 - \frac{i}{N}\right).$$
Theorem 2 proves unconditionally:
- $0 < S(N, t) \le 1$ and the exact factorial identity $S(N, t) = \dfrac{N!}{(N - t)!\,N^t}$;
- for all $0 \le t \le N$, $S(N, t) \le \exp\!\left(-\dfrac{t(t-1)}{2N}\right)$ (from $1 - x \le e^{-x}$);
- for all $0 \le t \le \lfloor N / 2 \rfloor$,
  $$S(N, t) \ge \exp\!\left(-\frac{t(t-1)}{2N} - \frac{t(t-1)(2t-1)}{6N^2}\right).$$

*Proof idea for the lower bound.* Define $g(x) = (1 - x) e^{x + x^2}$. Its derivative $g'(x) = x(1 - 2x) e^{x + x^2} \ge 0$ on $[0, 1/2]$ with $g(0) = 1$, giving $1 - x \ge e^{-x - x^2}$ for all $x \in [0, 1/2]$ without invoking logarithms or Taylor series. Multiplying over $i = 0, \dots, t - 1$ (each satisfying $i/N \le 1/2$) and summing $\sum_{i=0}^{t-1} i^2 = t(t-1)(2t-1)/6$ yields the bound.

### Theorem 3 (`RhoAutomorphismExact.ramanujan_Q_finite_bounds`)
*Original unconditional finite-$N$ Gaussian sandwich for Ramanujan's $Q(N)$.*

For i.i.d. uniform draws on a space of size $N$, the expected draw index of the first collision is $E[K] = 1 + Q(N)$, where
$$Q(N) := \sum_{t=1}^N S(N, t) = \sum_{k=0}^{N-1} \prod_{i=0}^{k} \left(1 - \frac{i}{N}\right).$$
Theorem 3 proves for **every** $N \ge 1$:
$$\sqrt{\frac{\pi N}{2}} - 1 \;\le\; Q(N) \;\le\; \sqrt{\frac{\pi N}{2}} + 1.$$

*Proof technique.*
- **Lower bound (exact Ramanujan–Gamma integral representation).** Combining Theorem 2's factorial formula with $\binom{N}{t} t! (N - t)! = N!$ and Mathlib's `Real.Gamma_nat_eq_factorial` + `Real.Gamma_eq_integral` ($t! = \int_0^\infty e^{-x} x^t \, dx$), finite-sum linearity yields the exact integral identity
  $$1 + Q(N) = \sum_{t=0}^N \binom{N}{t} \frac{t!}{N^t} = \int_0^\infty e^{-x} \left(1 + \frac{x}{N}\right)^N dx.$$
  For all $u \ge 0$, the auxiliary function $h(u) = (1 + u) e^{u^2/2 - u}$ has $h(0) = 1$ and $h'(u) = u^2 e^{u^2/2 - u} \ge 0$, so $1 + u \ge e^{u - u^2/2}$. Setting $u = x / N$, raising to the $N$-th power, and multiplying by $e^{-x}$ gives $e^{-x}(1 + x/N)^N \ge e^{-x^2/(2N)}$ pointwise on $(0, \infty)$. Integrating and applying Mathlib's `integral_gaussian_Ioi` yields $1 + Q(N) \ge \sqrt{\pi N / 2}$, i.e., $Q(N) \ge \sqrt{\pi N / 2} - 1$ for **all** $N \ge 1$ with zero truncation error or small-$N$ case splits.
- **Upper bound.** Splitting off the $t = 1$ term ($S(N, 1) = 1$) and using $S(N, k+2) \le e^{-(k+1)^2/(2N)} \le \int_k^{k+1} e^{-x^2/(2N)} dx$ (by monotonicity of the Gaussian on $[0, \infty)$), telescoping interval integrals give $Q(N) \le 1 + \int_0^{N-1} e^{-x^2/(2N)} dx \le 1 + \sqrt{\pi N / 2}$.
- **Quotient instantiation.** When $m \mid (r - 1)$ and $N_q = 1 + (r - 1)/m$, we have $r / m \le N_q \le r / m + 1$, giving the zero-error lower bound and explicit upper bound
  $$\sqrt{\frac{\pi r}{2m}} \;\le\; 1 + Q(N_q) \;\le\; \sqrt{\frac{\pi r}{2m}} + 2 + \sqrt{\frac{\pi}{2}}.$$

### Theorem 4 (`RhoAutomorphismExact.useful_quotient_collision_exact_prob`)
*Original exact finite linear-algebra counting theorem.*

For prime $r$, subgroup $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ of order $m$, and any secret $d \in \mathbb{Z}/r\mathbb{Z}$, a quadruple $(a_1, b_1, a_2, b_2) \in (\mathbb{Z}/r\mathbb{Z})^4$ yields a nonzero quotient collision iff $\exists u \in \Lambda$ with $a_1 + d b_1 = u (a_2 + d b_2) \neq 0$, and is *useful* iff $b_1 \neq u b_2$. Constructing explicit `Equiv` bijections onto $\Lambda \times (\mathbb{Z}/r\mathbb{Z})^\times \times \mathbb{Z}/r\mathbb{Z} \times \mathbb{Z}/r\mathbb{Z}$ (total) and $\Lambda \times (\mathbb{Z}/r\mathbb{Z})^\times \times (\mathbb{Z}/r\mathbb{Z})^\times \times \mathbb{Z}/r\mathbb{Z}$ (useful), Theorem 4 proves:
- $|\mathrm{total}| = m r^2 (r - 1)$ and $|\mathrm{useful}| = m r (r - 1)^2$;
- exact useful-collision ratio $|\mathrm{useful}| / |\mathrm{total}| = (r - 1)/r = 1 - 1/r$;
- every useful collision uniquely determines $d = (u a_2 - a_1)/(b_1 - u b_2)$.

---

## 3. Universal Cyclotomic Fruitless-Cycle Obstructions and Escape Mechanisms (Theorems 5–8)

On the quotient $G / \Lambda$, a $k$-adding walk maintains a canonical orbit representative $x_t$ and steps by $x_{t+1} = \mathrm{rep}([x_t + R_{h([x_t])}]) = \lambda_t (x_t + R_{i_t})$, where $\lambda_t \in \Lambda$ is the canonicalizing automorphism twist and $i_t \in \mathrm{Fin}\;k$. Unlike plain Pollard-$\rho$ on $G$, the twists $\lambda_t$ can cause **fruitless cycles** that return to $x_0$ with identical linear representation $(a_L, b_L) = (a_0, b_0)$, producing $0 \cdot d = 0$ and trapping the walk forever.

### Theorem 5 (`RhoAutomorphismExact.affine_walk_unrolling_and_fruitless_criterion`)
*Original exact algebraic walk unrolling.*

Over any commutative ring $R$, Theorem 5 proves by induction on $L$ that
$$x_L = \left(\prod_{t=0}^{L-1} \lambda_t\right) x_0 + \sum_{j \in \mathrm{Fin}\;k} \left(\sum_{t : i_t = j} \prod_{s=t}^{L-1} \lambda_s\right) R_j.$$
Testing $(x_0, R) = (1, 0)$ and $(0, \delta_j)$ establishes the **exact iff characterization**: a pattern $(\lambda, i)$ satisfies $x_L = x_0$ identically for all $x_0, (R_j)$ if and only if
$$\prod_{t=0}^{L-1} \lambda_t = 1 \qquad \text{and} \qquad \forall j \in \mathrm{Fin}\;k,\quad W_j(\lambda, i) := \sum_{t : i_t = j} \prod_{s=t}^{L-1} \lambda_s = 0.$$
Whenever this holds, tracking $(a_t, b_t)$ via $R_j = c_j + d e_j$ forces $(a_L, b_L) = (a_0, b_0)$ identically, and any ring homomorphism $\varphi : R \to+* S$ preserves the fruitless-cycle equations (descending cyclotomic solutions in $\mathbb{Z}[\zeta_m]$ directly to every finite field $\mathbb{F}_r$ with $m \mid r - 1$).

### Theorem 6 (`RhoAutomorphismExact.fruitless_short_cycle_classification`)
*Original Universal Cyclotomic Fruitless-Cycle Obstruction Theorem.*

Working over the exact cyclotomic rings $\mathbb{Z}$ ($m = 2$, units $\{\pm 1\}$), `GaussianInt` $\mathbb{Z}[i]$ ($m = 4$, units $\{\pm 1, \pm i\}$), and Eisenstein $\mathbb{Z}[\omega]$ ($m = 6$, modeled concretely as $\mathbb{Z} \times \mathbb{Z}$ with multiplication `eisenMul` and verified ring homomorphism `eisenEval ω` into any ring with $\omega^2 + \omega + 1 = 0$), Theorem 6 establishes:

| Order $m$ | Cyclotomic Ring | Universal $L = 2$ Cycles | Fresh-Step $P_2$ | Universal Odd-$L$ / $L = 3$ Cycles | Fresh-Step $P_3$ |
|---:|---|---|---:|---|---:|
| **2** | $\mathbb{Z}$ | Unique: $(-1, -1)$, $i_0 = i_1$ | $\dfrac{1}{2k}$ | **None for ANY odd $L$** (via $\mathbb{Z} \to \mathbb{F}_2$) | $0$ |
| **4** | $\mathbb{Z}[i]$ (`GaussianInt`) | Unique: $(-1, -1)$, $i_0 = i_1$ | $\dfrac{1}{4k}$ | **None for ANY odd $L$** (via $\mathbb{Z}[i]/(1+i) \cong \mathbb{F}_2$) | $0$ |
| **6** | $\mathbb{Z}[\omega]$ (Eisenstein) | Unique: $(-1, -1)$, $i_0 = i_1$ | $\dfrac{1}{6k}$ | **Exact two at $L = 3$:** $(\omega, \omega, \omega)$ & $(\omega^2, \omega^2, \omega^2)$, $i_0 = i_1 = i_2$ | $\dfrac{1}{18 k^2}$ |

Three structural insights proved in Theorem 6 deserve emphasis:
1. **Canonical-Representative Closure:** Why is $P_2 = \frac{1}{mk}$ rather than $\frac{1}{m^2 k}$, and $P_3 = \frac{1}{18 k^2}$ rather than $\frac{2}{(6k)^3}$? Once the fresh twists and step indices reach step $L - 1$, the algebraic identities
   $$(-1)(x_0 + r_0) + r_0 = -x_0, \qquad \omega(\omega(x_0 + r_0) + r_0) + r_0 = \omega^2 x_0, \qquad \omega^2(\omega^2(x_0 + r_0) + r_0) + r_0 = \omega x_0$$
   land *directly inside the orbit $[x_0]$*. Because $x_0$ is already the canonical representative of $[x_0]$, the final twist $\lambda_{L-1}$ is deterministically forced with probability $1$, leaving only $L - 1$ fresh random pairs $(\lambda_t, i_{t+1}) \in \mu_m \times \mathrm{Fin}\;k$.
2. **All-Odd-Length Impossibility for $m \in \{2, 4\}$:** The ring homomorphism $\psi : \mathbb{Z}[i] \to \mathbb{F}_2$, $\psi(a + bi) = a + b \pmod 2$ (kernel $(1 + i)$) maps every fourth root of unity $\{1, i, -1, -i\}$ to $1 \in \mathbb{F}_2$ (as does $\mathbb{Z} \to \mathbb{F}_2$ for $\{\pm 1\}$). Hence vanishing of every step weight forces every index multiplicity $\#\{t : i_t = j\}$ to be even, contradicting $\sum_j \#\{t : i_t = j\} = L$ for every **odd** $L$. By contrast, in $\mathbb{Z}[\omega]$, $1 + \omega + \omega^2 = 0$ creates a genuine length-3 obstruction.
3. **Universal Primitive 4-Cycle Witness:** For any $k \ge 2$ and distinct $j_0 \neq j_1 \in \mathrm{Fin}\;k$, the pattern $\lambda = (1, -1, 1, -1)$ on $(j_0, j_1, j_0, j_1)$ satisfies $\prod \lambda_t = 1$ and $W_j = 0$ over **every** commutative ring $R$ (hence for all $m \in \{2, 4, 6\}$), while its 2-step prefix $(1, -1)$ does not return to $x_0$ whenever $1 + 1 \neq 0$. This explains why 1-step (2-cycle) lookahead still leaves 4-cycles as the dominant trap when $k$ is small (as observed empirically in Monte Carlo probes at $m = 2, k = 16$ and analyzed by Bos–Kleinjung–Lenstra 2010).

### Theorems 7 & 8 (`naive_walk_survival_obstruction` and `cycle_escape_and_positive_twist_tradeoff`)
*Original survival obstruction, sharp doubling-escape threshold, and positive-twist tradeoff.*

- **Theorem 7:** Under fresh-step 2-cycle hazard $\frac{1}{mk}$, avoiding 2-cycles over $L$ steps succeeds with probability at most $(1 - \frac{1}{mk})^L \le \exp(-L/(mk))$. Sustaining survival probability $\ge \varepsilon \in (0, 1)$ forces $k \ge \frac{L}{m \log(1/\varepsilon)}$—for $L = \Theta(\sqrt{r / m})$, an unmitigated naive walk requires table size $k = \Omega(\sqrt{r / m})$.
- **Theorem 8(a) — Sharp Doubling-Escape Theorem:** Replacing a detected 2- or 3-cycle step with orbit doubling $x \mapsto \mathrm{rep}([2x])$ avoids fixed points and 2-cycles on nonzero orbits iff $2 \notin U$ and $4 \notin U$. By Lagrange's theorem, $a \in U \implies r \mid (a^{|U|} - 1)$. Inspecting the exact factorizations
  $$2^6 - 1 = 63 = 3^2 \cdot 7, \qquad 4^6 - 1 = 4095 = 3^2 \cdot 5 \cdot 7 \cdot 13, \qquad 4^4 - 1 = 255 = 3 \cdot 5 \cdot 17,$$
  proves that $r > 13$ is necessary and sufficient for $|U| \in \{2, 6\}$, whereas $|U| = 4$ requires $r > 17$. Formalization caught the $r = 17, m = 4$ prime exception, which Theorem 8 certifies as sharp via the explicit order-4 subgroup $U = \langle 4 \rangle \le (\mathbb{Z}/17\mathbb{Z})^\times$ where $2 \cdot (2x) = 4x \in U \cdot x$ creates a doubling 2-cycle on every nonzero orbit.
- **Theorem 8(b) — Positive-Twist Immunity vs. $\sqrt{m}$ Cost Penalty:** Restricting to $\lambda_t = +1$ ensures $W_j = \#\{t : i_t = j\} \in \mathbb{N}$, which is strictly positive for every occurring index, eliminating **all** universal fruitless cycles of **every** length $L \ge 1$ in $\mathbb{Z}$. However, forcing $\lambda_t = +1$ multiplies work by $m$ expected additions per step, converting $\sqrt{\pi r / (2m)}$ quotient steps into $m\sqrt{\pi r / (2m)} = \sqrt{\pi m r / 2} > \sqrt{\pi r / 2}$ group operations—strictly slower than plain Pollard-$\rho$ for all $m \ge 2$. This proves why lookahead/doubling escape (or cycle abort), rather than twist rejection, is structurally necessary.

---

## 4. Automorphism-Enhanced Shoup GGM Lower Bound and Nine-Curve Envelope (Theorems 9–10)

### Theorem 9 (`RhoAutomorphismExact.automorphism_ggm_shoup_lower_bound`)
*Original order-$m$ automorphism-orbit generalization of Shoup (EUROCRYPT 1997).*

In Shoup's Generic Group Model augmented with an order-$m$ automorphism orbit oracle $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ ($|\Lambda| = m$), $q$ generic group operations produce affine polynomials $F_i(X) = a_i + b_i X \in \mathbb{F}_r[X]$ ($i \in \mathrm{Fin}\;q$) followed by a final guess $g \in \mathbb{F}_r$. Conditioning on no prior collision, the canonical transcript is fixed independent of the uniform secret $d \in \mathbb{F}_r$, and the adversary learns information or wins only if $d$ lies in the bad-secret set `ggmBadSet`:
1. a nontrivial orbit collision $F_i(d) = u \cdot F_j(d)$ for some $i < j, u \in \Lambda$ with $F_i \neq u F_j$;
2. a nontrivial zero hit $F_i(d) = 0$ for some $i$ with $F_i \neq 0$; or
3. a lucky guess $d = g$.

Since each nonzero polynomial $F_i - u F_j$ and $F_i$ has `natDegree ≤ 1`, Mathlib's `Polynomial.card_roots'` bounds its root set by at most $1$ secret $d$. Taking a finite union bound over $\binom{q}{2} \cdot m$ orbit-pair checks, $q$ zero checks, and $1$ guess proves
$$|\mathrm{ggmBadSet}| \le m \binom{q}{2} + q + 1, \qquad \Pr_{d \leftarrow \mathbb{F}_r}[d \in \mathrm{ggmBadSet}] \le \frac{m \binom{q}{2} + q + 1}{r}.$$
Moreover, for every $m \ge 2$, the exact quadratic inequality $2(m\binom{q}{2} + q + 1) \le m q^2 + 2$ converts any success target $\varepsilon > 0$ into $q \ge \sqrt{(2 \varepsilon r - 2)/m}$, and in particular at $\varepsilon = 1/2$ into the sharp query floor
$$q \ge \sqrt{\frac{r - 2}{m}}.$$

### Theorem 10 (`RhoAutomorphismExact.deployed_curves_tight_security_envelope`)
*Original concrete synthesis across nine deployed curves.*

Theorem 10 brings together Theorems 1, 3, 7, 8, and 9 across all nine deployed elliptic-curve parameters:
1. **Concrete Unconditional Certificates:** For every $(r, m, b)$ in the 9-curve table (`secp256k1`, `Curve25519`, `NIST P-256`, `NIST P-384`, `NIST P-521`, `BLS12-381`, `BN254`, `Pallas`, `Vesta`), Theorem 10 proves unconditionally: $m \in \{2, 6\}$, $m \mid (r - 1)$, $r > 13$, exact bit-length $2^{b-1} < r < 2^b$, the exact finite-$N$ Ramanujan collision bounds $\sqrt{\pi r / (2m)} \le 1 + Q(N_q)$ and $Q(N_q) \le \sqrt{\pi N_q / 2} + 1$, and naive $k = 32$ collapse $(1 - \frac{1}{32m})^{320m} \le e^{-10}$.
2. **Universal Prime-Curve Synthesis:** For any prime $r > 13$ with $m \in \{2, 6\}$ and $m \mid (r - 1)$, there exists an order-$m$ subgroup $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ simultaneously satisfying exact quotient cardinality $1 + (r - 1)/m$, doubling-escape safety ($2, 4 \notin \Lambda$), the Automorphism-GGM upper bound $(m\binom{q}{2} + q + 1)/r$, and the $\varepsilon = 1/2$ query floor $q \ge \sqrt{(r - 2)/m}$.
3. **Universal Tightness Ratio & Automorphism Bit-Gains:**
   $$\frac{\sqrt{\pi r / (2m)}}{\sqrt{r / m}} = \sqrt{\frac{\pi}{2}} \in (1.25, 1.26), \qquad \frac{1}{2}\log_2 2 = \frac{1}{2}, \qquad \frac{1}{2}\log_2 6 \in (1.29, 1.30).$$

| Curve | $r$ (Exact Bit Length) | $\log_2 r$ | $m$ | Quotient UB ($\sqrt{\frac{\pi r}{2m}}$) | Automorphism-GGM LB ($\varepsilon = \frac{1}{2}$) | Auto Gain (bits) |
|---|---:|---:|---:|---:|---:|---:|
| `secp256k1` | 256-bit | $256.00$ | 6 | $2^{127.03}$ | $2^{126.71}$ | $1.2925$ |
| `Curve25519` | 253-bit | $252.00$ | 2 | $2^{125.83}$ | $2^{125.50}$ | $0.5000$ |
| `NIST P-256` | 256-bit | $256.00$ | 2 | $2^{127.83}$ | $2^{127.50}$ | $0.5000$ |
| `NIST P-384` | 384-bit | $384.00$ | 2 | $2^{191.83}$ | $2^{191.50}$ | $0.5000$ |
| `NIST P-521` | 521-bit | $521.00$ | 2 | $2^{260.33}$ | $2^{260.00}$ | $0.5000$ |
| `BLS12-381` ($\mathbb{G}_1$) | 255-bit | $254.86$ | 6 | $2^{126.46}$ | $2^{126.14}$ | $1.2925$ |
| `BN254` ($\mathbb{G}_1$) | 254-bit | $253.60$ | 6 | $2^{125.83}$ | $2^{125.51}$ | $1.2925$ |
| `Pallas` | 255-bit | $254.00$ | 6 | $2^{126.03}$ | $2^{125.71}$ | $1.2925$ |
| `Vesta` | 255-bit | $254.00$ | 6 | $2^{126.03}$ | $2^{125.71}$ | $1.2925$ |

---

## 5. Formalization Architecture, Scope Boundaries, and Verification

- **Palomar Specification Hygiene:** [`Challenge.lean`](Challenge.lean) is 269 lines (19.1 KiB, well under the 300-line / 32 KiB limit), starts with `module`, uses Mathlib-only `public import`s, and introduces zero custom `structure`, `inductive`, or `class` types. All helper definitions are mirrored identically in [`RhoAutomorphismExact/Defs.lean`](RhoAutomorphismExact/Defs.lean) inside `@[expose] public section` so `Challenge.lean` and `Solution.lean` elaborate every theorem signature to definitionally identical terms.
- **Explicit Scope Boundaries:** Primality certificates for the nine 253–521 bit curve orders and curve group-order identities $|E(\mathbb{F}_p)| = r$ are isolated as explicit hypotheses (`Fact (Nat.Prime r)`) in Theorem 10's universal prime-curve synthesis rather than proved from Weierstrass coordinates; Theorems 2–3 model i.i.d. uniform birthday draws rather than Markov-chain mixing of $k$-adding walks; and Theorem 9 formalizes Shoup's canonical polynomial transcript root-counting bound rather than an interactive bitstring-encoding GGM game wrapper.
- **Methodology & Verification:** Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases. All ten theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, zero warnings under `lake build --wfail`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` (`Your solution is okay!`, separate from any Palomar Registry sandboxed verification).

---

## References

- J. M. Pollard, *Monte Carlo Methods for Index Computation (mod p)*, Mathematics of Computation **32**(143), 918–924 (1978). `doi:10.1090/S0025-5718-1978-0491431-9`
- V. Shoup, *Lower Bounds for Discrete Logarithms and Related Problems*, EUROCRYPT 1997, LNCS **1233**, pp. 256–266 (1997). `doi:10.1007/3-540-69053-0_18`
- M. J. Wiener and R. J. Zuccherato, *Faster Attacks on Elliptic Curve Cryptosystems*, SAC 1998, LNCS **1556**, pp. 190–200 (1999). `doi:10.1007/3-540-48892-8_15`
- R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Improving the Parallelized Pollard Lambda Search on Anomalous Binary Curves*, Mathematics of Computation **69**(232), 1699–1705 (2000). `doi:10.1090/S0025-5718-99-01119-9`
- R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Faster Point Multiplication on Elliptic Curves with Efficient Endomorphisms*, CRYPTO 2001, LNCS **2139**, pp. 190–200 (2001). `doi:10.1007/3-540-44647-8_11`
- J. W. Bos, T. Kleinjung, and A. K. Lenstra, *On the Use of the Negation Map in the Pollard Rho Method*, ANTS-IX 2010, LNCS **6197**, pp. 66–82 (2010). `doi:10.1007/978-3-642-14518-6_9`
- `kzoacn/math`, *ec-dlog-lean-v1: Machine-Checked Subexponential ECDLP Formalization*, `https://github.com/kzoacn/math`
