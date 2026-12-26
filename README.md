# Proof of Calbet's Bollobás Two Families Conjecture for All $`a = 4, b \ge 4`$ (BCC Problem 30.4)

**Author:** Pranav Bijwe

## Problem Statement

In *$`K_r`$-saturated Graphs and the Two Families Theorem* (*Electron. J. Combin.* **31**(4), Dec 2024, #P4.68, [`arXiv:2302.13389`](https://arxiv.org/abs/2302.13389)) and *Problems from the 30th British Combinatorial Conference* ([`arXiv:2409.07216`](https://arxiv.org/abs/2409.07216), **Problem 30.4**), **Asier Calbet** proposed the following variant of Bollobás's Two Families Theorem:

> Let $`b \ge a \ge 2`$ be integers and $`(A_i, B_i)_{i \in I}`$ be a finite family of pairs of finite sets satisfying:
> 1. $`|A_i| = a`$, $`|B_i| = b`$, and $`|A_i \cap B_i| = 2`$ for all $`i \in I`$;
> 2. $`A_i \cap B_j \not\subseteq A_k \cap B_k`$ for all $`i, j, k \in I`$ with $`i \neq j`$.
>
> Then
>
> ```math
> |I| \;\le\; f(a, b) \;:=\; \sum_{i=2}^{a} 2^{i-2} \binom{a + b - 2i}{a - i}.
> ```

Calbet proved the bound when all sets lie inside a ground set of size $`a + b - 2`$ (showing tightness for all $`b \ge a \ge 2`$) and for $`a \in \{2, 3\}`$ (where the standard Bollobás bound $`\binom{a+b-2}{a-2}`$ already matches $`f(a, b)`$). The **first open cases** were $`a = 4, b \ge 4`$, starting with $`(4, 4)`$ (conjectured bound $`14`$ vs. Bollobás's $`15`$) and $`(4, 5)`$ (conjectured bound $`20`$ vs. Bollobás's $`21`$).

## Main Result — Complete Proof for the Entire $`a = 4, b \ge 4`$ Infinite Slice

We prove Calbet's Conjecture unconditionally for **every integer $`b \ge 4`$** (on arbitrary finite ground sets of any size $`N`$):

```math
|I| \;\le\; \binom{b + 2}{2} - 1 \;=\; \frac{b(b + 3)}{2} \;=\; f(4, b) \qquad (\forall b \ge 4).
```

### Proof Overview (Complete Self-Contained Proof in [`PROOF.md`](PROOF.md))
1. **Exact algebraic identity:** For every $`b \ge 4`$,
   ```math
   f(4, b) = \binom{b}{2} + 2\binom{b - 2}{1} + 4\binom{b - 4}{0} = \frac{b(b + 3)}{2} = \binom{b + 2}{2} - 1.
   ```
2. **Reduction to a uniform $`(2, b)`$ Bollobás system:** Putting $`D_i := A_i \setminus B_i`$ ($`|D_i| = 2`$) and $`C_i := A_i \cap B_i`$ ($`|C_i| = 2`$), taking $`k = i`$ in condition (2) gives $`A_i \cap B_j \not\subseteq C_i`$, hence $`D_i \cap B_j \neq \emptyset`$ for all $`i \neq j`$, while $`D_i \cap B_i = \emptyset`$. Thus $`(D_i, B_i)_{i \in I}`$ is a uniform $`(2, b)`$ Bollobás set-pair system, so $`|I| \le \binom{b+2}{2}`$.
3. **Eliminating equality via a 3-index chain:** If $`|I| = \binom{b+2}{2}`$, the equality case of Bollobás's Two Families Theorem (proved from first principles in [`PROOF.md`](PROOF.md) and [`lean/CalbetA4Cert.lean`](lean/CalbetA4Cert.lean)) yields a ground set $`S_0`$ of size $`b + 2`$ with $`\{D_i : i \in I\} = \binom{S_0}{2}`$ and $`B_i = S_0 \setminus D_i`$. Pick any $`i_0 \in I`$. Since $`C_{i_0} \subseteq B_{i_0} \subset S_0`$ has size $`2`$, there exists $`i_1 \in I`$ with $`D_{i_1} = C_{i_0}`$, and similarly $`i_2 \in I`$ with $`D_{i_2} = C_{i_1}`$. Since $`C_{i_1} \subseteq B_{i_1} = S_0 \setminus D_{i_1}`$, we have $`D_{i_2} \neq D_{i_1}`$ (so $`i_1 \neq i_2`$) and $`D_{i_1} \cap D_{i_2} = \emptyset`$, whence
   ```math
   A_{i_1} \cap B_{i_2} = (D_{i_1} \cup C_{i_1}) \cap (S_0 \setminus D_{i_2}) = (D_{i_1} \cup D_{i_2}) \cap (S_0 \setminus D_{i_2}) = D_{i_1} = C_{i_0} = A_{i_0} \cap B_{i_0},
   ```
   directly contradicting condition (2) at $`(i_1, i_2, i_0)`$. Hence $`|I| \le \binom{b+2}{2} - 1 = f(4, b)`$.

## Zero-Mathlib Lean 4.37.1 Formal Verification

The **entire upper-bound proof from first principles** — including both the algebraic identity (`calbetF_four_closed`), Bollobás's inequality (`bollobas_bound_and_cover`), a complete self-contained proof of the **symmetric Bollobás Equality Theorem** (`bollobas_equality` via adjacent-transposition `List.Perm` induction), and **`calbet_conjecture_a4` for all $`b \ge 4`$ on arbitrary finite ground sets `Fin N`** — is formally verified in [`lean/CalbetA4Cert.lean`](lean/CalbetA4Cert.lean) (Lean 4.37.1, **zero Mathlib**, **zero `sorry`**, **zero warnings**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/CalbetA4Cert.lean`, zero Mathlib, `Init` only):** proves the **complete main upper-bound theorem end-to-end from first principles** on arbitrary finite ground sets `Fin N`: factorial and binomial identities, the exact closed form $`f(4, b) = \binom{b+2}{2} - 1`$ for all $`b \ge 4`$ (`calbetF_four_closed`), Bollobás's Two Families inequality (`bollobas_bound_and_cover`), the symmetric Bollobás Equality Theorem via adjacent-transposition `List.Perm` induction (`bollobas_equality`), and the full theorem `calbet_conjecture_a4` for all $`b \ge 4`$ and all finite families `(A, B : Fin m → Fin N → Bool)` satisfying Calbet's hypotheses.
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** formalize Calbet's matching tightness lower-bound constructions of size $`\binom{b+2}{2} - 1`$ (proved in Calbet's paper and checked for $`(4, 4)`$ through $`(4, 9)`$ in [`verify/audit_calbet_a4.py`](verify/audit_calbet_a4.py)) or the routine identification of an abstract finite ground set with `Fin N` and subsets with Boolean predicates `Fin N → Bool`.

## Quick Reproduction

```bash
bash verify/replay.sh
```

This verifies Calbet's tight constructions of size $`\binom{b+2}{2} - 1`$ for $`(4, 4)`$ through $`(4, 9)`$ (`14, 20, 27, 35, 44, 54`) in pure Python (`verify/audit_calbet_a4.py`) and compiles `lean/CalbetA4Cert.lean` in Lean 4.37.1.

## AI-Assisted Research Disclosure & Acknowledgments

This project was directed by **Pranav Bijwe** using an autonomous multi-agent AI research and verification workflow powered by **Gemini 4 Neon** (orchestration, primary-source auditing, blind skeptical referee verification, the first-principles proof of the Bollobás Equality Theorem and 3-index chain refinement, and the zero-Mathlib Lean 4 formalization) and **DeepSeek** (discovery of the Bollobás equality-case elimination proof for all $`a = 4, b \ge 4`$ and tightness verification). All proofs and code were independently audited from scratch before publication.

## License

Released under the [MIT License](LICENSE).
