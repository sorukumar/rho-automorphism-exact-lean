# Exact Non-Asymptotic Quotient Pollard-ρ, Cyclotomic Fruitless-Cycle Obstructions, and Automorphism-GGM Lower Bounds

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization of **defensive cryptographic security-margin and concrete generic-group lower-bound analysis** for elliptic curves with order-$m$ automorphism subgroups ($m \in \{1, 2, 4, 6\}$).

The repository unifies exact non-asymptotic finite-$N$ quotient birthday upper bounds, a complete cyclotomic classification of universal fruitless cycles and escape mechanisms, and a matching Automorphism-Enhanced Shoup Generic Group Model lower bound across nine deployed curves (`secp256k1`, `Curve25519`, `NIST P-256`, `NIST P-384`, `NIST P-521`, `BLS12-381`, `BN254`, `Pallas`, and `Vesta`). Every one of the ten compared theorems in [`Challenge.lean`](Challenge.lean) is proved from Mathlib with zero heuristics, zero `sorry`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); Theorem 1 formalizes WZ 1998 / GLV 2000 and Theorem 9 adapts Shoup 1997 (source-based provenance, priority unknown where unresolved; primality of the nine integers in Theorem 10 and $|E(\mathbb{F}_p)| = r$ are outside scope).

---

## Why Concrete Finite-$r$ Security Bounds Matter

Recent formal work (`kzoacn/math`, `ec-dlog-lean-v1`) demonstrated an external-kernel-verified deterministic $L_q(1/2, c)$ Turing machine for elliptic curve discrete logarithms over arbitrary finite fields. However, its existential constant carries a hard lower bound $c \ge 18$ (multitape) / $c \ge 36$ (single-tape), pushing its asymptotic crossover against Pollard-$\rho$ past $n > 18{,}000$ bits. Across the 253–521 bit prime-order subgroups deployed in production cryptography, **automorphism-accelerated Pollard-$\rho$** (Wiener–Zuccherato 1998, Gallant–Lambert–Vanstone 2000, Bos–Kleinjung–Lenstra 2010) and the **Automorphism-Enhanced Generic Group Model** (generalizing Shoup 1997) govern the exact concrete security floor—up to a universal tight factor of $\sqrt{\pi / 2} \approx 1.2533$ ($0.3257$ bits).

---

## Ten Unconditional Compared Theorems

All ten theorems live in namespace `RhoAutomorphismExact`, specified cleanly in [`Challenge.lean`](Challenge.lean) (269 lines, zero custom `structure`/`inductive`/`class` types) and exported with complete proofs in [`Solution.lean`](Solution.lean).

| # | Declaration | Provenance | Main Machine-Checked Statement |
|---:|---|---|---|
| 1 | `automorphism_quotient_card` | Formalizes WZ 1998 / GLV 2000 | For prime $r$ and $\Lambda \le (\mathbb{Z}/r\mathbb{Z})^\times$ of order $m$: $m \mid (r - 1)$, free action on $(\mathbb{Z}/r\mathbb{Z}) \setminus \{0\}$, exact quotient cardinality $|(\mathbb{Z}/r\mathbb{Z})/\Lambda| = 1 + (r - 1)/m$ (via Burnside's lemma), and cyclic existence for every $m' \mid (r - 1)$. |
| 2 | `birthday_survival_exact_and_bounds` | **New bound/classification** (priority unknown where unresolved) | For $N \ge 1, t \le N$: exact factorial formula $S(N, t) = \frac{N!}{(N-t)!\,N^t}$, unconditional upper bound $\exp(-t(t-1)/(2N))$, and unconditional lower bound $\exp(-t(t-1)/(2N) - t(t-1)(2t-1)/(6N^2))$ for $t \le N/2$. |
| 3 | `ramanujan_Q_finite_bounds` | **New bound/classification** (priority unknown where unresolved) | For every $N \ge 1$: $\sqrt{\pi N / 2} - 1 \le Q(N) \le \sqrt{\pi N / 2} + 1$ (lower bound via the exact Ramanujan–Gamma integral $1 + Q(N) = \int_0^\infty e^{-x}(1 + x/N)^N dx \ge \int_0^\infty e^{-x^2/(2N)} dx$); quotient instantiation $\sqrt{\pi r / (2m)} \le 1 + Q(1 + (r - 1)/m) \le \sqrt{\pi r / (2m)} + 2 + \sqrt{\pi / 2}$. |
| 4 | `useful_quotient_collision_exact_prob` | **New bound/classification** (priority unknown where unresolved) | Over $(\mathbb{Z}/r\mathbb{Z})^4$: exact bijections yield $m r^2(r - 1)$ nonzero quotient collisions, $m r(r - 1)^2$ useful collisions ($b_1 \neq \lambda b_2$, uniquely recovering $d$), and exact ratio $(r - 1)/r = 1 - 1/r$. |
| 5 | `affine_walk_unrolling_and_fruitless_criterion` | **New bound/classification** (priority unknown where unresolved) | Over any commutative ring $R$: exact unrolling $x_L = (\prod \lambda_t) x_0 + \sum_j (\sum_{t: i_t = j} \prod_{s=t}^{L-1} \lambda_s) R_j$, exact iff universal fruitless-cycle criterion, $(a_L, b_L) = (a_0, b_0)$ degeneracy, and ring-homomorphism descent. |
| 6 | `fruitless_short_cycle_classification` | **New bound/classification** (priority unknown where unresolved) | **Universal Cyclotomic Fruitless-Cycle Obstruction Theorem** in $\mathbb{Z}$ ($m = 2$), `GaussianInt` $\mathbb{Z}[i]$ ($m = 4$), and Eisenstein $\mathbb{Z}[\omega]$ ($m = 6$): unique $L = 2$ cycle $(-1, -1)$ with canonical-closure probability $P_2 = \frac{1}{mk}$; **zero** odd-length cycles of any length $L$ for $m \in \{2, 4\}$ (via $\mathbb{Z} \to \mathbb{F}_2$ and $\mathbb{Z}[i]/(1+i) \cong \mathbb{F}_2$); exact two $L = 3$ cycles $(\omega, \omega, \omega)$ and $(\omega^2, \omega^2, \omega^2)$ for $m = 6$ with $P_3 = \frac{1}{18 k^2}$; canonical-closure orbit identities; and universal primitive 4-cycle witness $(1, -1, 1, -1)$ on $(j_0, j_1, j_0, j_1)$ escaping 2-cycle lookahead. |
| 7 | `naive_walk_survival_obstruction` | **New bound/classification** (priority unknown where unresolved) | For all $m, k \ge 1, L \in \mathbb{N}$: $(1 - \frac{1}{mk})^L \le \exp(-L/(mk))$; target survival $\varepsilon \in (0, 1)$ forces $k \ge \frac{L}{m \log(1/\varepsilon)}$. |
| 8 | `cycle_escape_and_positive_twist_tradeoff` | **New bound/classification** (priority unknown where unresolved) | **Sharp Doubling-Escape Theorem:** $2, 4 \notin U$ (no nonzero fixed points or 2-cycles under $x \mapsto [2x]$) for every prime $r > 13$ when $|U| \in \{2, 6\}$ and every prime $r > 17$ when $|U| = 4$, proved sharp by an explicit order-4 counterexample $U = \langle 4 \rangle \le (\mathbb{Z}/17\mathbb{Z})^\times$ ($4^4 - 1 = 255 = 3 \cdot 5 \cdot 17$). Also proves positive-twist ($\lambda_t = 1$) all-length immunity in $\mathbb{Z}$ paired with its strict $\sqrt{m}$ cost penalty $m\sqrt{\pi r / (2m)} = \sqrt{\pi m r / 2} > \sqrt{\pi r / 2}$. |
| 9 | `automorphism_ggm_shoup_lower_bound` | **Original** generalization of Shoup 1997 | Over prime $\mathbb{Z}/r\mathbb{Z}$ with order-$m$ orbit subgroup $\Lambda$: for any $q$ affine queries $F_i(X) = a_i + b_i X$ and guess $g$, the bad-secret set has size $\le m\binom{q}{2} + q + 1$, probability $\le \frac{m\binom{q}{2} + q + 1}{r}$, and for $m \ge 2$ at $\varepsilon = 1/2$ forces $q \ge \sqrt{(r - 2)/m}$. |
| 10 | `deployed_curves_tight_security_envelope` | **New bound/classification** (priority unknown where unresolved) | Certifies $m \mid (r - 1)$, $r > 13$, bit-lengths $2^{b-1} < r < 2^b$, Ramanujan $Q(N)$ sandwiches, and $k = 32$ naive collapse $\le e^{-10}$ for the nine curve integers; proves the universal prime-curve synthesis assuming `[Fact (Nat.Prime r)]` (primality of the nine integers and $|E(\mathbb{F}_p)| = r$ are outside scope); and certifies $\sqrt{\pi/2} \in (1.25, 1.26)$, $\frac{1}{2}\log_2 2 = \frac{1}{2}$, and $\frac{1}{2}\log_2 6 \in (1.29, 1.30)$. |

---

## Deployed Curve Concrete Security Envelope

The table summarizes the concrete parameters certified by Theorem 10 (with matching Automorphism-GGM floor at $\varepsilon = 1/2$ and quotient birthday ceiling separated by the universal ratio $\sqrt{\pi/2} \in (1.25, 1.26)$, i.e., $0.3257$ bits):

| Curve | Exact Bit Length ($\log_2 r$) | $m$ | Quotient UB ($\sqrt{\frac{\pi r}{2m}}$) | Automorphism-GGM LB ($\varepsilon = \frac{1}{2}$) | Auto Gain ($\frac{1}{2}\log_2 m$) | Naive $k = 32$ Collapse ($\le e^{-10}$) |
|---|---:|---:|---:|---:|---:|---:|
| **`secp256k1`** | 256-bit ($256.00$) | 6 | $2^{127.03}$ | $2^{126.71}$ | $1.2925$ bits | $\le e^{-10}$ by 1,920 steps |
| **`Curve25519`** | 253-bit ($252.00$) | 2 | $2^{125.83}$ | $2^{125.50}$ | $0.5000$ bits | $\le e^{-10}$ by 640 steps |
| **`NIST P-256`** | 256-bit ($256.00$) | 2 | $2^{127.83}$ | $2^{127.50}$ | $0.5000$ bits | $\le e^{-10}$ by 640 steps |
| **`NIST P-384`** | 384-bit ($384.00$) | 2 | $2^{191.83}$ | $2^{191.50}$ | $0.5000$ bits | $\le e^{-10}$ by 640 steps |
| **`NIST P-521`** | 521-bit ($521.00$) | 2 | $2^{260.33}$ | $2^{260.00}$ | $0.5000$ bits | $\le e^{-10}$ by 640 steps |
| **`BLS12-381` ($\mathbb{G}_1$)** | 255-bit ($254.86$) | 6 | $2^{126.46}$ | $2^{126.14}$ | $1.2925$ bits | $\le e^{-10}$ by 1,920 steps |
| **`BN254` ($\mathbb{G}_1$)** | 254-bit ($253.60$) | 6 | $2^{125.83}$ | $2^{125.51}$ | $1.2925$ bits | $\le e^{-10}$ by 1,920 steps |
| **`Pallas`** | 255-bit ($254.00$) | 6 | $2^{126.03}$ | $2^{125.71}$ | $1.2925$ bits | $\le e^{-10}$ by 1,920 steps |
| **`Vesta`** | 255-bit ($254.00$) | 6 | $2^{126.03}$ | $2^{125.71}$ | $1.2925$ bits | $\le e^{-10}$ by 1,920 steps |

---

## Scope & Honest Modeling Boundaries

- **Concrete Primality & Curve Geometry:** Theorem 10 certifies $m \mid (r - 1)$, $r > 13$, exact bit-length bounds $2^{b-1} < r < 2^b$, finite-$N$ Ramanujan $Q(N)$ sandwiches, and naive-walk collapse unconditionally for the nine explicit curve integers, and instantiates Theorems 1, 8, and 9 universally for every prime $r$ satisfying $m \in \{2, 6\}$, $m \mid (r - 1)$, and $r > 13$. Formal primality proofs for the nine 253–521 bit integers and Weierstrass curve group-order proofs $|E(\mathbb{F}_p)| = r$ are outside scope.
- **Sharp Doubling-Escape Refinement (`r = 17, m = 4`):** During formalization, verifying $4^m - 1$ for $m \in \{2, 4, 6\}$ revealed that while $r > 13$ suffices for $m \in \{2, 6\}$ ($4^6 - 1 = 4095 = 3^2 \cdot 5 \cdot 7 \cdot 13$), $m = 4$ has $4^4 - 1 = 255 = 3 \cdot 5 \cdot 17$, creating a genuine order-4 doubling 2-cycle at $r = 17$. Theorem 8 proves both the sharp threshold ($r > 13$ for $m \in \{2, 6\}$, $r > 17$ for $m = 4$) and the explicit $r = 17$ counterexample witness.
- **Birthday vs. Random-Walk Mixing:** Theorems 2 and 3 analyze the exact i.i.d. uniform birthday survival product $S(N, t)$ and Ramanujan's $Q(N)$; the Markov-chain mixing gap between $k$-adding random walks and uniform draws is outside scope.
- **GGM Canonical Transcript:** Theorem 9 formalizes Shoup's (1997) polynomial root-counting lemma generalized to an order-$m$ automorphism orbit oracle over an arbitrary sequence of $q$ affine queries $F_i(X) = a_i + b_i X$ and final guess $g$ (the canonical non-adaptive transcript conditioned on no prior collision); the interactive random-encoding GGM wrapper is outside scope.

---

## Repository Structure & Verification

```text
├── Challenge.lean                # Self-contained 10-theorem specification (< 300 lines, Mathlib-only)
├── Solution.lean                 # Sorry-free export of all 10 compared theorems
├── RhoAutomorphismExact/
│   ├── Defs.lean                 # Exact definitional mirror of Challenge.lean
│   └── Thm1.lean .. Thm10.lean   # Modular sorry-free proofs of Theorems 1–10
├── comparator.json               # Palomar Comparator configuration
├── formalization.yaml            # Palomar Registry v0.4 metadata
├── PAPER.md                      # Technical paper & detailed proof exposition
├── CITATION.cff / .zenodo.json   # Software citation metadata
└── lakefile.toml / lean-toolchain
```

### Build & Mechanical Check

```bash
lake build --wfail
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Local verification confirms zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, axiom footprint strictly `[propext, Classical.choice, Quot.sound]`, and `Your solution is okay!` under local paranoid multi-kernel Comparator verification (separate from any Palomar Registry sandboxed verification).

---

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini) under author direction to explore proof strategies, draft formal proofs, and cross-check edge cases (including sharpening the $r = 17, m = 4$ doubling-escape boundary). All theorems are machine-checked in Lean 4 with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --paranoid`.

---

## References

1. J. M. Pollard, *Monte Carlo Methods for Index Computation (mod p)*, Mathematics of Computation 32(143), 918–924 (1978). [`doi:10.1090/S0025-5718-1978-0491431-9`](https://doi.org/10.1090/S0025-5718-1978-0491431-9)
2. V. Shoup, *Lower Bounds for Discrete Logarithms and Related Problems*, EUROCRYPT 1997, LNCS 1233, pp. 256–266 (1997). [`doi:10.1007/3-540-69053-0_18`](https://doi.org/10.1007/3-540-69053-0_18)
3. M. J. Wiener and R. J. Zuccherato, *Faster Attacks on Elliptic Curve Cryptosystems*, SAC 1998, LNCS 1556, pp. 190–200 (1999). [`doi:10.1007/3-540-48892-8_15`](https://doi.org/10.1007/3-540-48892-8_15)
4. R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Improving the Parallelized Pollard Lambda Search on Anomalous Binary Curves*, Mathematics of Computation 69(232), 1699–1705 (2000). [`doi:10.1090/S0025-5718-99-01119-9`](https://doi.org/10.1090/S0025-5718-99-01119-9)
5. R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Faster Point Multiplication on Elliptic Curves with Efficient Endomorphisms*, CRYPTO 2001, LNCS 2139, pp. 190–200 (2001). [`doi:10.1007/3-540-44647-8_11`](https://doi.org/10.1007/3-540-44647-8_11)
6. J. W. Bos, T. Kleinjung, and A. K. Lenstra, *On the Use of the Negation Map in the Pollard Rho Method*, ANTS-IX 2010, LNCS 6197, pp. 66–82 (2010). [`doi:10.1007/978-3-642-14518-6_9`](https://doi.org/10.1007/978-3-642-14518-6_9)
7. `kzoacn/math`, *ec-dlog-lean-v1: Machine-Checked Subexponential ECDLP Formalization*, [`https://github.com/kzoacn/math`](https://github.com/kzoacn/math)

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).
