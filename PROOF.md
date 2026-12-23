# Self-Contained Proof of Calbet's Conjecture (BCC 30.4) for All $`a = 4, b \ge 4`$

**Author:** Pranav Bijwe

## Theorem

Let $`b \ge 4`$ be an integer, and let $`(A_i, B_i)_{i \in I}`$ be a finite collection of pairs of finite sets satisfying:
1. $`|A_i| = 4`$, $`|B_i| = b`$, and $`|A_i \cap B_i| = 2`$ for all $`i \in I`$;
2. $`A_i \cap B_j \not\subseteq A_k \cap B_k`$ for all $`i, j, k \in I`$ with $`i \neq j`$.

Then

```math
|I| \;\le\; \binom{b + 2}{2} - 1 \;=\; \sum_{i=2}^{4} 2^{i-2}\binom{4 + b - 2i}{4 - i},
```

and this bound is sharp for every $`b \ge 4`$.

---

## Proof

### Step 1: Exact Closed Form of $`f(4, b)`$
For every integer $`b \ge 4`$,

```math
f(4, b) = \sum_{i=2}^{4} 2^{i-2}\binom{4 + b - 2i}{4 - i} = \binom{b}{2} + 2\binom{b - 2}{1} + 4\binom{b - 4}{0} = \frac{b(b - 1)}{2} + 2(b - 2) + 4 = \frac{b(b + 3)}{2} = \binom{b + 2}{2} - 1.
```

### Step 2: Reduction to a Uniform $`(2, b)`$ Bollobás Set-Pair System
For each $`i \in I`$, set $`C_i := A_i \cap B_i`$ and $`D_i := A_i \setminus B_i`$. By hypothesis (1), $`|C_i| = 2`$, $`|D_i| = 4 - 2 = 2`$, $`A_i = D_i \sqcup C_i`$, and $`D_i \cap B_i = \emptyset`$.

For any distinct $`i, j \in I`$, applying hypothesis (2) with $`k = i`$ yields $`A_i \cap B_j \not\subseteq C_i`$. Since $`A_i = D_i \sqcup C_i`$, there must exist an element $`x \in (A_i \cap B_j) \setminus C_i = D_i \cap B_j`$, so $`D_i \cap B_j \neq \emptyset`$.

Therefore, $`(D_i, B_i)_{i \in I}`$ is a symmetric uniform $`(2, b)`$ Bollobás set-pair system. By Bollobás's Two Families Theorem,

```math
|I| \;\le\; \binom{b + 2}{2}.
```

### Step 3: Self-Contained Proof of the Symmetric Bollobás Equality Theorem
Let $`X := \bigcup_{i \in I} (D_i \cup B_i)`$ ($`|X| = N \ge b + 2`$), and suppose for contradiction that $`|I| = \binom{b + 2}{2}`$.

For each linear ordering (permutation) $`\pi`$ of $`X`$, say that index $`i \in I`$ *separates* $`\pi`$ (written $`D_i <_\pi B_i`$) if every element of $`D_i`$ precedes every element of $`B_i`$ in $`\pi`$.
- Because $`D_i \cap B_j \neq \emptyset`$ whenever $`i \neq j`$, **at most one** index $`i \in I`$ can separate any given permutation $`\pi`$ (if $`D_i <_\pi B_i`$ and $`D_j <_\pi B_j`$, then letting $`x \in D_i`$ be maximal in $`\pi`$ and $`y \in D_j`$ be maximal in $`\pi`$, assuming $`x \le_\pi y`$ puts every element of $`B_j`$ strictly after $`y \ge_\pi x`$, forcing $`D_i \cap B_j = \emptyset`$, contradiction).
- Each fixed $`i \in I`$ separates exactly $`\frac{2!\,b!}{(b+2)!} N! = \binom{b+2}{2}^{-1} N!`$ permutations of $`X`$.
- Summing over all $`|I| = \binom{b+2}{2}`$ indices shows that **every permutation $`\pi`$ of $`X`$ is separated by a unique index $`i(\pi) \in I`$**.

Now we prove that $`S_0 := D_i \cup B_i`$ is **independent of** $`i \in I`$ via the following **Adjacent-Swap Invariance Lemma**:

Suppose two adjacent-swap permutations $`\pi = (P, x, y, Q)`$ and $`\pi' = (P, y, x, Q)`$ are separated by distinct indices $`i = i(\pi) \neq j = i(\pi')`$. Then $`x \in D_i`$ and $`y \in B_i`$ (otherwise swapping $`x, y`$ would preserve $`D_i <_\pi B_i`$). Let $`z \in X \setminus (D_i \cup B_i)`$ be arbitrary, and put $`P' := P \setminus \{z\}`$, $`Q' := Q \setminus \{z\}`$. Consider the five permutations

```math
\pi_1 = (P', x, y, z, Q'), \quad \pi_2 = (P', z, x, y, Q'), \quad \pi_3 = (P', y, x, z, Q'), \quad \pi_4 = (P', z, y, x, Q'), \quad \pi_5 = (P', y, z, x, Q').
```

Since $`z \notin D_i \cup B_i`$, moving $`z`$ does not change the relative order of $`D_i \cup B_i`$, so both $`\pi_1`$ and $`\pi_2`$ are separated by $`i`$. Let $`j_1 := i(\pi_3)`$ and $`k_1 := i(\pi_4)`$. Because $`\pi_3`$ differs from $`\pi_1`$ only by swapping $`x, y`$, we have $`j_1 \neq i`$, $`y \in D_{j_1}`$, $`x \in B_{j_1}`$, and since $`z`$ follows $`x \in B_{j_1}`$ in $`\pi_3`$, we must have $`z \notin D_{j_1}`$. Similarly, comparing $`\pi_4`$ with $`\pi_2`$ gives $`k_1 \neq i`$, $`y \in D_{k_1}`$, $`x \in B_{k_1}`$, and since $`z`$ precedes $`y \in D_{k_1}`$ in $`\pi_4`$, we must have $`z \notin B_{k_1}`$.

Now swapping $`(x, z)`$ in $`\pi_3`$ yields $`\pi_5`$; since $`x \notin D_{j_1}`$ (as $`x \in B_{j_1}`$) and $`z \notin D_{j_1}`$, $`j_1`$ still separates $`\pi_5`$. Likewise, swapping $`(z, y)`$ in $`\pi_4`$ yields $`\pi_5`$; since $`y \notin B_{k_1}`$ and $`z \notin B_{k_1}`$, $`k_1`$ still separates $`\pi_5`$. By uniqueness of the separator of $`\pi_5`$, we obtain $`j_1 = k_1`$, and therefore $`z \notin D_{j_1} \cup B_{j_1}`$. Thus $`\pi'`$ and $`\pi_3`$ induce the same linear order on $`D_{j_1} \cup B_{j_1}`$, so $`j_1`$ separates $`\pi'`$, forcing $`j = j_1`$ and hence $`z \notin D_j \cup B_j`$.

This shows $`D_j \cup B_j \subseteq D_i \cup B_i`$, and since both sets have size $`b + 2`$, $`D_j \cup B_j = D_i \cup B_i`$. Because adjacent transpositions generate all permutations of $`X`$ (and every $`i \in I`$ separates at least one permutation), there is a single set $`S_0 \subseteq X`$ of size $`b + 2`$ such that $`D_i \cup B_i = S_0`$ and $`B_i = S_0 \setminus D_i`$ for **every** $`i \in I`$.

Finally, for any $`2`$-subset $`T \subseteq S_0`$, pick a permutation $`\pi_T`$ placing $`T`$ before $`X \setminus T`$, and let $`j := i(\pi_T)`$. If $`D_j \neq T`$, then some $`x \in T \setminus D_j \subseteq B_j`$ precedes some $`y \in D_j \setminus T`$, contradicting $`D_j <_{\pi_T} B_j`$. Hence $`D_j = T`$, proving

```math
\{D_i : i \in I\} = \binom{S_0}{2}, \qquad B_i = S_0 \setminus D_i \quad (\forall i \in I).
```

*(This entire proof — including the adjacent-swap `List.Perm` induction — is formally machine-checked in `CalbetA4Cert.bollobas_equality` in [`lean/CalbetA4Cert.lean`](lean/CalbetA4Cert.lean).)*

### Step 4: Three-Index Chain Contradiction
Pick any index $`i_0 \in I`$. Because $`C_{i_0} = A_{i_0} \cap B_{i_0} \subseteq B_{i_0} \subset S_0`$ has cardinality $`2`$, there exists $`i_1 \in I`$ such that $`D_{i_1} = C_{i_0}`$. Likewise, $`C_{i_1} \subseteq B_{i_1} \subset S_0`$ has cardinality $`2`$, so there exists $`i_2 \in I`$ such that $`D_{i_2} = C_{i_1}`$.

Observe that:
- $`D_{i_1} \cap D_{i_2} = D_{i_1} \cap C_{i_1} \subseteq D_{i_1} \cap B_{i_1} = \emptyset`$;
- in particular $`D_{i_1} \neq D_{i_2}`$, so $`i_1 \neq i_2`$;
- since $`B_{i_2} = S_0 \setminus D_{i_2}`$ and $`A_{i_1} = D_{i_1} \cup C_{i_1} = D_{i_1} \cup D_{i_2} \subseteq S_0`$,

```math
A_{i_1} \cap B_{i_2} = (D_{i_1} \cup D_{i_2}) \cap (S_0 \setminus D_{i_2}) = D_{i_1} = C_{i_0} = A_{i_0} \cap B_{i_0}.
```

This directly contradicts hypothesis (2) at $`(i, j, k) = (i_1, i_2, i_0)`$.

Hence $`|I| \neq \binom{b+2}{2}`$, and therefore $`|I| \le \binom{b+2}{2} - 1 = f(4, b)`$. Tightness is attained by Calbet's ground-set-$`(b+2)`$ construction (independently verified for $`b = 4, \dots, 9`$ in `verify/audit_calbet_a4.py`). $`\square`$
