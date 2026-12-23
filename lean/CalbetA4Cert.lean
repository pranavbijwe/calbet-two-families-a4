/-
  CalbetA4Cert.lean
  Pure-kernel Lean 4.37.1 (Init only, ZERO sorry, ZERO custom axioms)

  Complete, self-contained formalization of:
  1. Exact algebraic identity for Calbet's Conjecture (BCC 30.4, arXiv:2409.07216 §30.4) at a = 4:
       f(4, b) = ∑_{i=2}^4 2^{i-2} * C(4 + b - 2i, 4 - i) = C(b + 2, 2) - 1   for all b ≥ 4.
  2. Bollobás's Two Families Theorem (1965) for all uniform (a, b) set-pair systems on Fin N:
       m ≤ C(a + b, a).
  3. Bollobás's Equality Characterization Theorem (proved completely from first principles via
     the adjacent-transposition / List.Perm invariance proof):
       if m = C(a + b, a), there exists S0 ⊆ Fin N such that B_i = S0 \ D_i for all i,
       and every a-subset T ⊆ S0 equals D_j for some j.
  4. Resolution of Calbet's Conjecture (BCC 30.4) for ALL a = 4, b ≥ 4:
       |I| ≤ f(4, b) = C(b + 2, 2) - 1.
-/

namespace CalbetA4Cert

/-! ## Section 1: Exact Combinatorial Arithmetic (`fact`, `choose`, `calbetF`) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    have h : choose (n + 1) 1 = choose n 0 + choose n 1 := rfl
    rw [h, choose_zero, choose_one n]
    omega

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    have h0 : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          have hstep : choose (m + 1) (k + 1) = choose m k + choose m (k + 1) := rfl
          rw [hstep, ih k (by omega), ih (k + 1) (by omega)]
    have hstep : choose (n + 1) (n + 1) = choose n n + choose n (n + 1) := rfl
    rw [hstep, choose_self n, h0 n (n + 1) (by omega)]

theorem choose_pos : ∀ n k, k ≤ n → 0 < choose n k
  | n, 0, _ => by rw [choose_zero]; omega
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    have hstep : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hstep]
    have h1 := choose_pos n k (by omega)
    omega

theorem choose_two_mul : ∀ n, 2 * choose n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := choose_two_mul (n + 1)
    have hstep : choose (n + 2) 2 = choose (n + 1) 1 + choose (n + 1) 2 := rfl
    rw [hstep, choose_one, Nat.mul_add, ih]
    have hsub1 : n + 1 - 1 = n := by omega
    have hsub2 : n + 2 - 1 = n + 1 := by omega
    rw [hsub1, hsub2]
    have h1 : (n + 2) * (n + 1) = 2 * (n + 1) + (n + 1) * n := by
      have : n + 2 = 2 + n := by omega
      rw [this, Nat.add_mul, Nat.mul_comm n (n + 1)]
    omega

theorem choose_mul_fact : ∀ n k, k ≤ n → choose n k * (fact k * fact (n - k)) = fact n
  | n, 0, _ => by
    simp [choose_zero, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    by_cases hk : k = n
    · subst hk
      simp [choose_self, fact]
    · have hk_le : k ≤ n := by omega
      have hk1_le : k + 1 ≤ n := by omega
      have ih1 := choose_mul_fact n k hk_le
      have ih2 := choose_mul_fact n (k + 1) hk1_le
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2]
      have hstep : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [hstep, Nat.add_mul]
      have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
        have : fact (k + 1) = (k + 1) * fact k := rfl
        rw [this]
        calc
          choose n k * ((k + 1) * fact k * fact (n - k))
              = (k + 1) * (choose n k * (fact k * fact (n - k))) := by
                  rw [Nat.mul_assoc (k + 1), Nat.mul_left_comm]
          _ = (k + 1) * fact n := by rw [ih1]
      have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
        have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          conv => lhs; rw [hsub]
          simp [fact]
          rw [← hsub]
        rw [hf]
        calc
          choose n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1))))
              = (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                  rw [Nat.mul_left_comm (fact (k + 1)), Nat.mul_left_comm]
          _ = (n - k) * fact n := by rw [ih2]
      rw [t1, t2, ← Nat.add_mul]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [hsum]
      rfl

theorem choose_add_mul_fact (a b : Nat) :
    choose (a + b) a * (fact a * fact b) = fact (a + b) := by
  have h := choose_mul_fact (a + b) a (Nat.le_add_right a b)
  rwa [Nat.add_sub_cancel_left] at h

/-- Calbet's conjectured bound `f(a, b) = ∑_{i=2}^a 2^{i-2} * C(a + b - 2i, a - i)`. -/
def calbetF (a b : Nat) : Nat :=
  ((List.range (a + 1)).drop 2).foldl
    (fun acc i => acc + 2 ^ (i - 2) * choose (a + b - 2 * i) (a - i)) 0

theorem calbetF_four_eq (b : Nat) :
    calbetF 4 b = choose b 2 + 2 * choose (b - 2) 1 + 4 * choose (b - 4) 0 := by
  simp only [calbetF, List.range, List.range.loop, List.drop, List.foldl]
  have h1 : 4 + b - 2 * 2 = b := by omega
  have h2 : 4 + b - 2 * 3 = b - 2 := by omega
  have h3 : 4 + b - 2 * 4 = b - 4 := by omega
  rw [h1, h2, h3]
  simp

theorem calbetF_four_closed (b : Nat) (hb : 4 ≤ b) :
    calbetF 4 b = choose (b + 2) 2 - 1 := by
  rw [calbetF_four_eq, choose_one, choose_zero]
  have h1 := choose_two_mul b
  have h2 := choose_two_mul (b + 2)
  have hmul : (b + 2) * (b + 1) = b * (b - 1) + 4 * b + 2 := by
    have : b = (b - 1) + 1 := by omega
    conv => lhs; rw [this]
    conv => rhs; rw [this]
    generalize b - 1 = k
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_sub_cancel]
    omega
  have hsub : b + 2 - 1 = b + 1 := by omega
  rw [hsub] at h2
  omega

/-! ## Section 2: List Helpers and Permutations via `List.Perm` and `perms` -/

theorem list_sum_replicate : ∀ n c : Nat, (List.replicate n c).sum = n * c
  | 0, _ => by simp
  | n + 1, c => by
    simp only [List.replicate_succ, List.sum_cons, list_sum_replicate n c]
    rw [Nat.succ_mul, Nat.add_comm]

theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ L : List α, L.Nodup → (L.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map hinj xs hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y x hfy ▸ hy)

theorem list_nodup_append {α : Type} :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∉ L2) → (L1 ++ L2).Nodup
  | [], L2, _, h2, _ => h2
  | x :: xs, L2, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, list_nodup_append xs L2 h1.2 h2 (fun y hy => hdisj y (by simp [hy]))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact h1.1 h
    · exact hdisj x (by simp) h

theorem list_nodup_flatMap {α β : Type} (f : α → List β) :
    ∀ (L : List α), L.Nodup →
      (∀ x ∈ L, (f x).Nodup) →
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) →
      (L.flatMap f).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | x :: xs, hnd, hfx, hdisj => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    apply list_nodup_append (f x) (xs.flatMap f)
    · exact hfx x (by simp)
    · exact list_nodup_flatMap f xs hnd.2
        (fun y hy => hfx y (by simp [hy]))
        (fun y hy w hw hne => hdisj y (by simp [hy]) w (by simp [hw]) hne)
    · intro z hzx hzs
      rw [List.mem_flatMap] at hzs
      rcases hzs with ⟨y, hy, hzy⟩
      have hne : x ≠ y := fun h => hnd.1 (h ▸ hy)
      exact hdisj x (by simp) y (by simp [hy]) hne z hzx hzy

theorem exists_of_countP_pos {α : Type} (p : α → Bool) :
    ∀ L : List α, 0 < L.countP p → ∃ x ∈ L, p x = true
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.countP_cons] at h
    cases hpx : p x with
    | true => exact ⟨x, by simp, hpx⟩
    | false =>
      rw [hpx] at h
      simp at h
      rcases h with ⟨y, hy, hpy⟩
      exact ⟨y, by simp [hy], hpy⟩

def insertEverywhere {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

theorem insertEverywhere_length {α : Type} (x : α) :
    ∀ L : List α, (insertEverywhere x L).length = L.length + 1
  | [] => rfl
  | y :: ys => by
    simp [insertEverywhere, insertEverywhere_length x ys]

theorem mem_insertEverywhere_iff {α : Type} (x : α) :
    ∀ (L π : List α), π ∈ insertEverywhere x L ↔ ∃ L1 L2, L = L1 ++ L2 ∧ π = L1 ++ x :: L2
  | [], π => by
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · intro h; exact ⟨[], [], rfl, h⟩
    · rintro ⟨L1, L2, hL, rfl⟩
      cases L1 with
      | nil =>
        cases L2 with
        | nil => rfl
        | cons _ _ => simp at hL
      | cons _ _ => simp at hL
  | y :: ys, π => by
    simp only [insertEverywhere, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨π', hπ', rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · rw [mem_insertEverywhere_iff x ys π'] at hπ'
        rcases hπ' with ⟨L1, L2, rfl, rfl⟩
        exact ⟨y :: L1, L2, rfl, rfl⟩
    · rintro ⟨L1, L2, hL, rfl⟩
      cases L1 with
      | nil =>
        simp only [List.nil_append] at hL ⊢
        left; rw [hL]
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at hL
        rcases hL with ⟨rfl, rfl⟩
        right
        refine ⟨zs ++ x :: L2, ?_, rfl⟩
        rw [mem_insertEverywhere_iff]
        exact ⟨zs, L2, rfl, rfl⟩

theorem mem_perms_iff {α : Type} :
    ∀ (U π : List α), π ∈ perms U ↔ π.Perm U
  | [], π => by
    simp [perms, List.perm_nil]
  | x :: xs, π => by
    simp only [perms, List.mem_flatMap]
    constructor
    · rintro ⟨π', hπ', hmem⟩
      rw [mem_perms_iff xs π'] at hπ'
      rw [mem_insertEverywhere_iff] at hmem
      rcases hmem with ⟨L1, L2, rfl, rfl⟩
      exact List.perm_middle.trans (List.Perm.cons x hπ')
    · intro hperm
      have hx : x ∈ π := hperm.mem_iff.mpr (by simp)
      rcases List.append_of_mem hx with ⟨L1, L2, rfl⟩
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · rw [mem_perms_iff]
        have h1 : (x :: (L1 ++ L2)).Perm (x :: xs) :=
          List.perm_middle.symm.trans hperm
        exact (List.perm_cons x).mp h1
      · rw [mem_insertEverywhere_iff]
        exact ⟨L1, L2, rfl, rfl⟩

theorem perms_length {α : Type} :
    ∀ U : List α, (perms U).length = fact U.length
  | [] => rfl
  | x :: xs => by
    simp only [perms, List.length_flatMap, List.length_cons, fact]
    have hmap : ((perms xs).map (fun L => (insertEverywhere x L).length))
              = List.replicate (perms xs).length (xs.length + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi : i < (perms xs).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_replicate]
        have hmem : (perms xs)[i]'hi ∈ perms xs := List.getElem_mem hi
        have hlen : ((perms xs)[i]'hi).length = xs.length :=
          ((mem_perms_iff xs _).mp hmem).length_eq
        rw [insertEverywhere_length, hlen]
    rw [hmap, list_sum_replicate, perms_length xs, Nat.mul_comm]

theorem insertEverywhere_nodup {α : Type} (x : α) :
    ∀ L : List α, x ∉ L → (insertEverywhere x L).Nodup
  | [], _ => by simp [insertEverywhere]
  | y :: ys, hnot => by
    have hxy : x ≠ y := fun h => hnot (by simp [h])
    have hnot' : x ∉ ys := fun h => hnot (by simp [h])
    simp only [insertEverywhere, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨π, _, hEq⟩
      injection hEq with h1 _
      exact hxy h1.symm
    · exact list_nodup_map (fun _ _ h => by injection h) _ (insertEverywhere_nodup x ys hnot')

theorem erase_insert_eq {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ L1 L2 : List α, x ∉ L1 → (L1 ++ x :: L2).erase x = L1 ++ L2
  | [], L2, _ => by simp
  | y :: ys, L2, hnot => by
    have hxy : y ≠ x := fun h => hnot (by simp [h])
    have hnot' : x ∉ ys := fun h => hnot (by simp [h])
    simp [beq_false_of_ne hxy, erase_insert_eq x ys L2 hnot']

theorem perms_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ U : List α, U.Nodup → (perms U).Nodup
  | [], _ => by simp [perms]
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx, hnd_xs⟩
    simp only [perms]
    apply list_nodup_flatMap (insertEverywhere x) (perms xs) (perms_nodup xs hnd_xs)
    · intro L hL
      have hperm : L.Perm xs := (mem_perms_iff xs L).mp hL
      exact insertEverywhere_nodup x L (fun h => hx (hperm.mem_iff.mp h))
    · intro L1 hL1 L2 hL2 hne π h1 h2
      rw [mem_insertEverywhere_iff] at h1 h2
      rcases h1 with ⟨A1, A2, rfl, rfl⟩
      rcases h2 with ⟨B1, B2, rfl, hEq⟩
      have hxA : x ∉ A1 ++ A2 := fun h => hx (((mem_perms_iff xs _).mp hL1).mem_iff.mp h)
      have hxB : x ∉ B1 ++ B2 := fun h => hx (((mem_perms_iff xs _).mp hL2).mem_iff.mp h)
      have hxA1 : x ∉ A1 := fun h => hxA (List.mem_append_left A2 h)
      have hxB1 : x ∉ B1 := fun h => hxB (List.mem_append_left B2 h)
      have he1 := erase_insert_eq x A1 A2 hxA1
      have he2 := erase_insert_eq x B1 B2 hxB1
      rw [hEq] at he1
      exact hne (he1.symm.trans he2)

theorem nodup_perm_of_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    {L1 L2 : List α} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (hmem : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1.Perm L2 := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ L1
  · have ha2 : a ∈ L2 := (hmem a).mp ha
    rw [List.Nodup.count h1, List.Nodup.count h2]
    simp [ha, ha2]
  · have ha2 : a ∉ L2 := fun h => ha ((hmem a).mpr h)
    rw [List.count_eq_zero_of_not_mem ha, List.count_eq_zero_of_not_mem ha2]

theorem perms_perm {α : Type} [BEq α] [LawfulBEq α]
    {U1 U2 : List α} (hnd : U1.Nodup) (hperm : U1.Perm U2) :
    (perms U1).Perm (perms U2) := by
  have hnd2 : U2.Nodup := hperm.nodup_iff.mp hnd
  refine nodup_perm_of_mem_iff (perms_nodup U1 hnd) (perms_nodup U2 hnd2) ?_
  intro π
  rw [mem_perms_iff, mem_perms_iff]
  exact ⟨fun h => h.trans hperm, fun h => h.trans hperm.symm⟩

/-! ## Section 3: The `precedes` Predicate and Exact Counting Lemma -/

def precedesAux {α : Type} (D B : α → Bool) : Bool → List α → Bool
  | _, [] => true
  | false, x :: xs => precedesAux D B (B x) xs
  | true, x :: xs => if D x then false else precedesAux D B true xs

def precedes {α : Type} (D B : α → Bool) (π : List α) : Bool :=
  precedesAux D B false π

theorem precedesAux_true_iff {α : Type} (D B : α → Bool) :
    ∀ π : List α, precedesAux D B true π = true ↔ ∀ x ∈ π, D x = false
  | [] => by simp [precedesAux]
  | x :: xs => by
    simp only [precedesAux]
    cases hDx : D x with
    | true =>
      simp only [ite_true, Bool.false_eq_true, false_iff]
      intro hall
      have h1 := hall x (by simp)
      rw [hDx] at h1; cases h1
    | false =>
      simp only [Bool.false_eq_true, ite_false, precedesAux_true_iff]
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hDx
        · exact h y hy
      · intro h y hy
        exact h y (List.mem_cons_of_mem x hy)

theorem precedesAux_append {α : Type} (D B : α → Bool) :
    ∀ (seenB : Bool) (L1 L2 : List α),
      precedesAux D B seenB (L1 ++ L2) =
        (precedesAux D B seenB L1 &&
          precedesAux D B (seenB || L1.any B) L2)
  | seenB, [], L2 => by
    simp [precedesAux]
  | false, x :: xs, L2 => by
    simp only [List.cons_append, precedesAux, List.any_cons, Bool.false_or]
    exact precedesAux_append D B (B x) xs L2
  | true, x :: xs, L2 => by
    simp only [List.cons_append, precedesAux, Bool.true_or]
    cases hDx : D x with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have h := precedesAux_append D B true xs L2
      simpa using h

theorem precedes_iff_no_B_before_D {α : Type} (D B : α → Bool) :
    ∀ π : List α,
      precedes D B π = true ↔
        ∀ L1 v L2 u L3, π = L1 ++ v :: L2 ++ u :: L3 → B v = true → D u = false := by
  intro π
  induction π with
  | nil =>
    simp only [precedes, precedesAux, true_iff]
    intro L1 v L2 u L3 h
    cases L1 <;> simp at h
  | cons x xs ih =>
    simp only [precedes, precedesAux]
    cases hBx : B x with
    | false =>
      have ih' : precedesAux D B false xs = true ↔ _ := ih
      rw [ih']
      constructor
      · intro h L1 v L2 u L3 hEq hBv
        cases L1 with
        | nil =>
          simp only [List.nil_append] at hEq
          rcases hEq with ⟨rfl, _⟩
          rw [hBx] at hBv; cases hBv
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, hEq'⟩
          exact h zs v L2 u L3 hEq' hBv
      · intro h L1 v L2 u L3 hEq hBv
        exact h (x :: L1) v L2 u L3 (by simp [hEq]) hBv
    | true =>
      rw [precedesAux_true_iff]
      constructor
      · intro h L1 v L2 u L3 hEq hBv
        cases L1 with
        | nil =>
          simp only [List.nil_append] at hEq
          rcases hEq with ⟨_, rfl⟩
          exact h u (by simp)
        | cons z zs =>
          simp only [List.cons_append] at hEq
          rcases hEq with ⟨_, rfl⟩
          exact h u (by simp)
      · intro h u hu
        rcases List.append_of_mem hu with ⟨L2, L3, rfl⟩
        exact h [] x L2 u L3 rfl hBx

theorem precedes_erase_outside {α : Type} [BEq α] [LawfulBEq α]
    (D B : α → Bool) (z : α) (hDz : D z = false) (hBz : B z = false) :
    ∀ L : List α, precedes D B (L.erase z) = precedes D B L := by
  intro L
  have aux : ∀ seenB (M : List α), precedesAux D B seenB (M.erase z) = precedesAux D B seenB M := by
    intro seenB M
    induction M generalizing seenB with
    | nil => rfl
    | cons y ys ih =>
      by_cases hyz : y == z
      · have heq : y = z := eq_of_beq hyz
        subst heq
        simp only [List.erase_cons, hyz, ite_true]
        cases seenB with
        | false => simp [precedesAux, hBz]
        | true => simp [precedesAux, hDz]
      · simp only [List.erase_cons, hyz, Bool.false_eq_true, ite_false]
        cases seenB with
        | false => simp [precedesAux, ih (B y)]
        | true =>
          simp only [precedesAux]
          cases D y <;> simp [ih true]
  exact aux false L

theorem precedes_insert_outside {α : Type} (D B : α → Bool) (z : α)
    (hDz : D z = false) (hBz : B z = false) (L1 L2 : List α) :
    precedes D B (L1 ++ z :: L2) = precedes D B (L1 ++ L2) := by
  simp only [precedes, precedesAux_append]
  cases h : (false || L1.any B) with
  | false => simp [precedesAux, hBz]
  | true => simp [precedesAux, hDz]

theorem countP_precedes_cons_outside {α : Type} (D B : α → Bool) (x : α)
    (hDx : D x = false) (hBx : B x = false) (xs : List α) :
    (perms (x :: xs)).countP (precedes D B) =
      (xs.length + 1) * (perms xs).countP (precedes D B) := by
  simp only [perms, List.countP_flatMap]
  have hterm : ∀ L ∈ perms xs,
      (insertEverywhere x L).countP (precedes D B) =
        if precedes D B L then xs.length + 1 else 0 := by
    intro L hL
    have hlen : L.length = xs.length := ((mem_perms_iff xs L).mp hL).length_eq
    have hall : ∀ π ∈ insertEverywhere x L, precedes D B π = precedes D B L := by
      intro π hπ
      rw [mem_insertEverywhere_iff] at hπ
      rcases hπ with ⟨L1, L2, rfl, rfl⟩
      exact precedes_insert_outside D B x hDx hBx L1 L2
    cases hP : precedes D B L with
    | true =>
      simp only [ite_true]
      have : (insertEverywhere x L).countP (precedes D B) = (insertEverywhere x L).length := by
        rw [List.countP_eq_length]
        intro π hπ
        rw [hall π hπ, hP]
      rw [this, insertEverywhere_length, hlen]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [List.countP_eq_zero]
      intro π hπ
      rw [hall π hπ, hP]
      simp
  have hsum : ∀ (Ms : List (List α)),
      (∀ L ∈ Ms, (insertEverywhere x L).countP (precedes D B) =
        if precedes D B L then xs.length + 1 else 0) →
      (Ms.map (fun L => (insertEverywhere x L).countP (precedes D B))).sum =
        (xs.length + 1) * Ms.countP (precedes D B) := by
    intro Ms hMs
    induction Ms with
    | nil => simp
    | cons L Ls ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [hMs L (by simp), ih (fun M hM => hMs M (by simp [hM]))]
      cases precedes D B L <;> simp [Nat.mul_add, Nat.add_comm]
  exact hsum (perms xs) hterm

theorem countP_precedes_append_outside {α : Type} (D B : α → Bool) :
    ∀ (U_out U_rest : List α),
      (∀ x ∈ U_out, D x = false ∧ B x = false) →
      (perms (U_out ++ U_rest)).countP (precedes D B) * fact U_rest.length =
        fact (U_out ++ U_rest).length * (perms U_rest).countP (precedes D B)
  | [], U_rest, _ => by
    simp [Nat.mul_comm]
  | x :: xs, U_rest, hout => by
    have hx := hout x (by simp)
    have hxs : ∀ y ∈ xs, D y = false ∧ B y = false := fun y hy => hout y (by simp [hy])
    have ih := countP_precedes_append_outside D B xs U_rest hxs
    simp only [List.cons_append]
    rw [countP_precedes_cons_outside D B x hx.1 hx.2 (xs ++ U_rest)]
    simp only [List.length_cons, fact]
    calc
      ((xs ++ U_rest).length + 1) * (perms (xs ++ U_rest)).countP (precedes D B) * fact U_rest.length
          = ((xs ++ U_rest).length + 1) * ((perms (xs ++ U_rest)).countP (precedes D B) * fact U_rest.length) := by
              rw [Nat.mul_assoc]
      _ = ((xs ++ U_rest).length + 1) * (fact (xs ++ U_rest).length * (perms U_rest).countP (precedes D B)) := by
              rw [ih]
      _ = ((xs ++ U_rest).length + 1) * fact (xs ++ U_rest).length * (perms U_rest).countP (precedes D B) := by
              rw [Nat.mul_assoc]

/-- Base case of counting: if `U_D ++ U_B` is Nodup with `D` true on `U_D` and `B` true on `U_B`
    (disjointly), then the permutations satisfying `precedes D B` are precisely `pD ++ pB`. -/
theorem countP_precedes_partition {α : Type} [BEq α] [LawfulBEq α]
    (D B : α → Bool) (U_D U_B : List α)
    (hnd : (U_D ++ U_B).Nodup)
    (hD : ∀ x ∈ U_D, D x = true ∧ B x = false)
    (hB : ∀ x ∈ U_B, D x = false ∧ B x = true) :
    (perms (U_D ++ U_B)).countP (precedes D B) = fact U_D.length * fact U_B.length := by
  let L_lhs := (perms (U_D ++ U_B)).filter (precedes D B)
  let L_rhs := (perms U_D).flatMap (fun pD => (perms U_B).map (fun pB => pD ++ pB))
  have hnd_D : U_D.Nodup := (List.nodup_append.mp hnd).1
  have hnd_B : U_B.Nodup := (List.nodup_append.mp hnd).2.1
  have hnd_lhs : L_lhs.Nodup := (perms_nodup (U_D ++ U_B) hnd).filter _
  have hnd_rhs : L_rhs.Nodup := by
    apply list_nodup_flatMap _ (perms U_D) (perms_nodup U_D hnd_D)
    · intro pD _
      exact list_nodup_map (fun _ _ h => List.append_cancel_left h) _ (perms_nodup U_B hnd_B)
    · intro pD1 hp1 pD2 hp2 hne π h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨pB1, _, rfl⟩
      rcases h2 with ⟨pB2, _, hEq⟩
      have hlen1 : pD1.length = U_D.length := ((mem_perms_iff U_D pD1).mp hp1).length_eq
      have hlen2 : pD2.length = U_D.length := ((mem_perms_iff U_D pD2).mp hp2).length_eq
      have htake : (pD1 ++ pB1).take U_D.length = (pD2 ++ pB2).take U_D.length := by rw [hEq]
      rw [List.take_left' hlen1, List.take_left' hlen2] at htake
      exact hne htake
  have hmem : ∀ π, π ∈ L_lhs ↔ π ∈ L_rhs := by
    intro π
    simp only [L_lhs, L_rhs, List.mem_filter, mem_perms_iff, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨hperm, hprec⟩
      let pD := π.take U_D.length
      let pB := π.drop U_D.length
      have hsplit : pD ++ pB = π := List.take_append_drop U_D.length π
      have hpD_noB : ∀ x ∈ pD, B x = false := by
        intro v hv
        cases hBv : B v with
        | false => rfl
        | true =>
          have hv_mem : v ∈ U_D ++ U_B := hperm.mem_iff.mp (hsplit ▸ List.mem_append_left pB hv)
          have hDv : D v = false := by
            rcases List.mem_append.mp hv_mem with h | h
            · rw [(hD v h).2] at hBv; cases hBv
            · exact (hB v h).1
          have hcount_tot : π.countP D = U_D.length := by
            rw [hperm.countP_eq D, List.countP_append]
            have c1 : U_D.countP D = U_D.length := List.countP_eq_length.mpr (fun x hx => (hD x hx).1)
            have c2 : U_B.countP D = 0 := List.countP_eq_zero.mpr (fun x hx => by simp [(hB x hx).1])
            omega
          have hcount_pD : pD.countP D < U_D.length := by
            have hlt : pD.countP D < pD.length := by
              have hle := List.countP_le_length (p := D) (l := pD)
              by_cases heq : pD.countP D = pD.length
              · have := List.countP_eq_length.mp heq v hv
                rw [hDv] at this; cases this
              · omega
            have hplen : pD.length = U_D.length := by
              rw [List.length_take, hperm.length_eq, List.length_append]
              omega
            omega
          have hcount_pB : 0 < pB.countP D := by
            have : π.countP D = pD.countP D + pB.countP D := by
              conv => lhs; rw [← hsplit]
              exact List.countP_append
            omega
          rcases exists_of_countP_pos D pB hcount_pB with ⟨u, hu, hDu⟩
          rcases List.append_of_mem hv with ⟨A1, A2, hpD_eq⟩
          rcases List.append_of_mem hu with ⟨B1, B2, hpB_eq⟩
          have hπ_eq : π = A1 ++ v :: (A2 ++ B1) ++ u :: B2 := by
            rw [← hsplit, hpD_eq, hpB_eq]
            simp [List.append_assoc]
          have hDu_false := (precedes_iff_no_B_before_D D B π).mp hprec A1 v (A2 ++ B1) u B2 hπ_eq hBv
          rw [hDu] at hDu_false; cases hDu_false
      have hnd_π : π.Nodup := hperm.nodup_iff.mpr hnd
      have hnd_split : (pD ++ pB).Nodup := hsplit.symm ▸ hnd_π
      have hnd_pD : pD.Nodup := (List.nodup_append.mp hnd_split).1
      have hpD_sub : ∀ x ∈ pD, x ∈ U_D := by
        intro x hx
        have hmem_all : x ∈ U_D ++ U_B := hperm.mem_iff.mp (hsplit ▸ List.mem_append_left pB hx)
        rcases List.mem_append.mp hmem_all with h | h
        · exact h
        · have h1 := hpD_noB x hx
          have h2 := (hB x h).2
          rw [h1] at h2; cases h2
      have hpD_len : pD.length = U_D.length := by
        rw [List.length_take, hperm.length_eq, List.length_append]
        omega
      have hpD_perm : pD.Perm U_D := by
        have hmem_iff : ∀ x, x ∈ pD ↔ x ∈ U_D := by
          intro x
          refine ⟨hpD_sub x, ?_⟩
          intro hx
          apply Classical.byContradiction
          intro hnx
          have nodup_len_le : ∀ (A B : List α), A.Nodup → (∀ y ∈ A, y ∈ B) → A.length ≤ B.length := by
            intro A
            induction A with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a as iha =>
              intro B hndA hsubA
              rw [List.nodup_cons] at hndA
              have haB : a ∈ B := hsubA a (by simp)
              have hsub_as : ∀ y ∈ as, y ∈ B.erase a := by
                intro y hy
                have hne : y ≠ a := fun h => hndA.1 (h ▸ hy)
                exact (List.mem_erase_of_ne hne).mpr (hsubA y (by simp [hy]))
              have hle := iha (B.erase a) hndA.2 hsub_as
              have hlen_er : (B.erase a).length + 1 = B.length := by
                rw [List.length_erase_of_mem haB]
                have : 0 < B.length := List.length_pos_of_mem haB
                omega
              simp only [List.length_cons]
              omega
          have hle := nodup_len_le pD (U_D.erase x) hnd_pD (fun y hy => by
            have hne : y ≠ x := fun h => hnx (h ▸ hy)
            exact (List.mem_erase_of_ne hne).mpr (hpD_sub y hy))
          have hlen_er : (U_D.erase x).length + 1 = U_D.length := by
            rw [List.length_erase_of_mem hx]
            have : 0 < U_D.length := List.length_pos_of_mem hx
            omega
          omega
        exact nodup_perm_of_mem_iff hnd_pD hnd_D hmem_iff
      have hpB_perm : pB.Perm U_B := by
        have h1 : (pD ++ pB).Perm (U_D ++ U_B) := hsplit.symm ▸ hperm
        have h2 : (U_D ++ pB).Perm (U_D ++ U_B) := (hpD_perm.symm.append_right pB).trans h1
        exact (List.perm_append_left_iff U_D).mp h2
      exact ⟨pD, hpD_perm, pB, hpB_perm, hsplit⟩
    · rintro ⟨pD, hpD, pB, hpB, rfl⟩
      refine ⟨hpD.append hpB, ?_⟩
      rw [precedes_iff_no_B_before_D]
      intro L1 v L2 u L3 hEq hBv
      have hv_not_pD : v ∉ pD := by
        intro hv
        have := (hD v (hpD.mem_iff.mp hv)).2
        rw [this] at hBv; cases hBv
      have hu_pB : u ∈ pB := by
        have hv_idx : pD.length ≤ L1.length := by
          apply Classical.byContradiction
          intro hlt
          have hlt' : L1.length < pD.length := by omega
          have hget : (pD ++ pB)[L1.length]'(by rw [List.length_append]; omega) =
                      (L1 ++ v :: L2 ++ u :: L3)[L1.length]'(by simp) := by
            congr 1
          rw [List.getElem_append_left hlt'] at hget
          have hr : (L1 ++ v :: L2 ++ u :: L3)[L1.length]'(by simp) = v := by
            simp [List.getElem_append_right (Nat.le_refl _)]
          rw [hr] at hget
          exact hv_not_pD (hget ▸ List.getElem_mem hlt')
        have hdrop := congrArg (List.drop pD.length) hEq
        rw [List.drop_left] at hdrop
        have hdrop2 : (L1 ++ v :: L2 ++ u :: L3).drop pD.length
                    = L1.drop pD.length ++ v :: L2 ++ u :: L3 := by
          have : L1 ++ v :: L2 ++ u :: L3 = L1 ++ (v :: L2 ++ u :: L3) := by simp [List.append_assoc]
          rw [this, List.drop_append_of_le_length hv_idx]
          simp [List.append_assoc]
        rw [hdrop2] at hdrop
        rw [hdrop]
        simp
      exact (hB u (hpB.mem_iff.mp hu_pB)).1
  have hperm_lr : L_lhs.Perm L_rhs := nodup_perm_of_mem_iff hnd_lhs hnd_rhs hmem
  have hlen_lhs : L_lhs.length = (perms (U_D ++ U_B)).countP (precedes D B) := by
    simp [L_lhs, List.countP_eq_length_filter]
  have hlen_rhs : L_rhs.length = fact U_D.length * fact U_B.length := by
    simp only [L_rhs, List.length_flatMap]
    have hmap : ((perms U_D).map (fun pD => ((perms U_B).map (fun pB => pD ++ pB)).length))
              = List.replicate (perms U_D).length (perms U_B).length := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp
    rw [hmap, list_sum_replicate, perms_length, perms_length]
  rw [← hlen_lhs, hperm_lr.length_eq, hlen_rhs]

theorem filter_partition_perm {α : Type} (D B : α → Bool) :
    ∀ U : List α, (∀ x ∈ U, !(D x && B x) = true) →
      U.Perm (U.filter (fun x => !(D x || B x)) ++ (U.filter D ++ U.filter B))
  | [], _ => List.Perm.nil
  | x :: xs, hdisj => by
    have hx := hdisj x (by simp)
    have hxs : ∀ y ∈ xs, !(D y && B y) = true := fun y hy => hdisj y (by simp [hy])
    have ih := filter_partition_perm D B xs hxs
    cases hDx : D x <;> cases hBx : B x
    · simp only [List.filter_cons, hDx, hBx, Bool.or_false, Bool.not_false, ite_true,
                 Bool.false_eq_true, ite_false, List.cons_append]
      exact List.Perm.cons x ih
    · simp only [List.filter_cons, hDx, hBx, Bool.false_or, Bool.not_true,
                 Bool.false_eq_true, ite_false, ite_true]
      exact (List.Perm.cons x ih).trans (by
        have h1 : (x :: (xs.filter (fun y => !(D y || B y)) ++ (xs.filter D ++ xs.filter B))).Perm
                  ((xs.filter (fun y => !(D y || B y)) ++ xs.filter D) ++ x :: xs.filter B) := by
          rw [← List.append_assoc]
          exact List.perm_middle.symm
        simpa [List.append_assoc] using h1)
    · simp only [List.filter_cons, hDx, hBx, Bool.true_or, Bool.not_true,
                 Bool.false_eq_true, ite_false, ite_true]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · simp [hDx, hBx] at hx

theorem countP_precedes_mul_choose {α : Type} [BEq α] [LawfulBEq α]
    (U : List α) (hnd : U.Nodup) (D B : α → Bool)
    (hdisj : ∀ x ∈ U, !(D x && B x) = true) :
    (perms U).countP (precedes D B) * choose (U.countP D + U.countP B) (U.countP D) =
      fact U.length := by
  let U_out := U.filter (fun x => !(D x || B x))
  let U_D := U.filter D
  let U_B := U.filter B
  have hperm : U.Perm (U_out ++ (U_D ++ U_B)) := filter_partition_perm D B U hdisj
  have hnd' : (U_out ++ (U_D ++ U_B)).Nodup := hperm.nodup_iff.mp hnd
  have hnd_DB : (U_D ++ U_B).Nodup := (List.nodup_append.mp hnd').2.1
  have hD : ∀ x ∈ U_D, D x = true ∧ B x = false := by
    intro x hx
    rw [List.mem_filter] at hx
    have hd := hdisj x hx.1
    rw [hx.2] at hd
    cases hBx : B x <;> simp_all
  have hB : ∀ x ∈ U_B, D x = false ∧ B x = true := by
    intro x hx
    rw [List.mem_filter] at hx
    have hd := hdisj x hx.1
    rw [hx.2] at hd
    cases hDx : D x <;> simp_all
  have hout : ∀ x ∈ U_out, D x = false ∧ B x = false := by
    intro x hx
    rw [List.mem_filter] at hx
    cases hDx : D x <;> cases hBx : B x <;> simp_all
  have h1 := countP_precedes_append_outside D B U_out (U_D ++ U_B) hout
  have h2 := countP_precedes_partition D B U_D U_B hnd_DB hD hB
  have hc_eq : (perms U).countP (precedes D B) =
               (perms (U_out ++ (U_D ++ U_B))).countP (precedes D B) :=
    (perms_perm hnd hperm).countP_eq _
  have hlen_eq : (U_out ++ (U_D ++ U_B)).length = U.length := hperm.length_eq.symm
  have hD_len : U_D.length = U.countP D := by simp [U_D, List.countP_eq_length_filter]
  have hB_len : U_B.length = U.countP B := by simp [U_B, List.countP_eq_length_filter]
  rw [hc_eq, ← hD_len, ← hB_len]
  have hfac := choose_add_mul_fact U_D.length U_B.length
  have hstep : (perms (U_out ++ (U_D ++ U_B))).countP (precedes D B) *
               choose (U_D.length + U_B.length) U_D.length *
               (fact U_D.length * fact U_B.length) =
               fact U.length * (fact U_D.length * fact U_B.length) := by
    calc
      (perms (U_out ++ (U_D ++ U_B))).countP (precedes D B) *
          choose (U_D.length + U_B.length) U_D.length * (fact U_D.length * fact U_B.length)
        = (perms (U_out ++ (U_D ++ U_B))).countP (precedes D B) *
          (choose (U_D.length + U_B.length) U_D.length * (fact U_D.length * fact U_B.length)) := by
            rw [Nat.mul_assoc]
      _ = (perms (U_out ++ (U_D ++ U_B))).countP (precedes D B) * fact (U_D.length + U_B.length) := by
            rw [hfac]
      _ = (perms (U_out ++ (U_D ++ U_B))).countP (precedes D B) * fact (U_D ++ U_B).length := by
            rw [List.length_append]
      _ = fact (U_out ++ (U_D ++ U_B)).length * (perms (U_D ++ U_B)).countP (precedes D B) := h1
      _ = fact U.length * (fact U_D.length * fact U_B.length) := by rw [hlen_eq, h2]
  have hpos : 0 < fact U_D.length * fact U_B.length :=
    Nat.mul_pos (fact_pos _) (fact_pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos hstep

/-! ## Section 4: Bollobás's Two Families Theorem and Equality Characterization -/

def card {N : Nat} (S : Fin N → Bool) : Nat :=
  (List.finRange N).countP S

def inter {N : Nat} (S T : Fin N → Bool) : Fin N → Bool :=
  fun x => S x && T x

def sdiff {N : Nat} (S T : Fin N → Bool) : Fin N → Bool :=
  fun x => S x && !T x

def subset {N : Nat} (S T : Fin N → Bool) : Prop :=
  ∀ x, S x = true → T x = true

def disjoint {N : Nat} (S T : Fin N → Bool) : Prop :=
  ∀ x, !(S x && T x) = true

theorem mem_finRange (x : Fin N) : x ∈ List.finRange N :=
  List.mem_finRange x

theorem precedes_disjoint_of_cross {N : Nat}
    (Di Bi Dj Bj : Fin N → Bool)
    (hdisj_i : disjoint Di Bi)
    (hij : ∃ x, Di x = true ∧ Bj x = true)
    (hji : ∃ y, Dj y = true ∧ Bi y = true)
    (π : List (Fin N)) (hperm : π.Perm (List.finRange N)) :
    ¬ (precedes Di Bi π = true ∧ precedes Dj Bj π = true) := by
  rintro ⟨hi, hj⟩
  rcases hij with ⟨x, hDix, hBjx⟩
  rcases hji with ⟨y, hDjy, hBiy⟩
  have hxy : x ≠ y := by
    intro h; subst h
    have := hdisj_i x
    simp [hDix, hBiy] at this
  have hx : x ∈ π := hperm.mem_iff.mpr (mem_finRange x)
  have hy : y ∈ π := hperm.mem_iff.mpr (mem_finRange y)
  rcases List.append_of_mem hx with ⟨L1, L2, hπ1⟩
  have hy_in : y ∈ L1 ∨ y ∈ L2 := by
    have : y ∈ L1 ++ x :: L2 := hπ1 ▸ hy
    rcases List.mem_append.mp this with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact False.elim (hxy rfl)
      · exact Or.inr h'
  rcases hy_in with hyL1 | hyL2
  · rcases List.append_of_mem hyL1 with ⟨A1, A2, rfl⟩
    have hπ_eq : π = A1 ++ y :: A2 ++ x :: L2 := by
      rw [hπ1]
    have hfalse := (precedes_iff_no_B_before_D Di Bi π).mp hi A1 y A2 x L2 hπ_eq hBiy
    rw [hDix] at hfalse; cases hfalse
  · rcases List.append_of_mem hyL2 with ⟨B1, B2, rfl⟩
    have hπ_eq : π = L1 ++ x :: B1 ++ y :: B2 := by
      rw [hπ1]; simp [List.append_assoc]
    have hfalse := (precedes_iff_no_B_before_D Dj Bj π).mp hj L1 x B1 y B2 hπ_eq hBjx
    rw [hDjy] at hfalse; cases hfalse

theorem sum_countP_le_and_eq {α : Type} (L : List α) {m : Nat} (P : Fin m → α → Bool)
    (hdisj : ∀ x ∈ L, ∀ i j : Fin m, i ≠ j → ¬ (P i x = true ∧ P j x = true)) :
    let S := ((List.finRange m).map (fun i => L.countP (P i))).sum
    S ≤ L.length ∧ (S = L.length → ∀ x ∈ L, ∃ i : Fin m, P i x = true) := by
  induction L with
  | nil =>
    simp only [List.countP_nil, List.length_nil]
    have h0 : ∀ (Is : List (Fin m)), (Is.map (fun _ => 0)).sum = 0 := by
      intro Is; induction Is with | nil => rfl | cons _ _ ih => simp [ih]
    simp [h0]
  | cons x xs ih =>
    have hdisj_xs : ∀ y ∈ xs, ∀ i j : Fin m, i ≠ j → ¬ (P i y = true ∧ P j y = true) :=
      fun y hy => hdisj y (by simp [hy])
    have ⟨ih_le, ih_eq⟩ := ih hdisj_xs
    have hsum_cons :
        ((List.finRange m).map (fun i => (x :: xs).countP (P i))).sum =
        ((List.finRange m).map (fun i => if P i x then 1 else 0)).sum +
        ((List.finRange m).map (fun i => xs.countP (P i))).sum := by
      have aux : ∀ (Is : List (Fin m)),
          (Is.map (fun i => (x :: xs).countP (P i))).sum =
          (Is.map (fun i => if P i x then 1 else 0)).sum +
          (Is.map (fun i => xs.countP (P i))).sum := by
        intro Is
        induction Is with
        | nil => simp
        | cons i is ihi =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihi, List.countP_cons]
          rcases Bool.eq_false_or_eq_true (P i x) with hPix | hPix <;> simp [hPix] <;> omega
      exact aux (List.finRange m)
    have hx_le : ((List.finRange m).map (fun i => if P i x then 1 else 0)).sum ≤ 1 := by
      have aux : ∀ (Is : List (Fin m)), Is.Nodup →
          (∀ i j, i ∈ Is → j ∈ Is → i ≠ j → ¬ (P i x = true ∧ P j x = true)) →
          (Is.map (fun i => if P i x then 1 else 0)).sum ≤ 1 := by
        intro Is hnd hdj
        induction Is with
        | nil => simp
        | cons i is ihi =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          cases hPix : P i x with
          | false =>
            simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
            exact ihi hnd.2 (fun a b ha hb => hdj a b (by simp [ha]) (by simp [hb]))
          | true =>
            simp only [ite_true]
            have hzero : (is.map (fun j => if P j x then 1 else 0)).sum = 0 := by
              have hall_f : ∀ j ∈ is, P j x = false := by
                intro j hj
                have hne : i ≠ j := fun h => hnd.1 (h ▸ hj)
                cases hPjx : P j x with
                | false => rfl
                | true =>
                  exact False.elim (hdj i j (by simp) (by simp [hj]) hne ⟨hPix, hPjx⟩)
              clear ihi hnd hdj hPix
              induction is with
              | nil => simp
              | cons j js ihj =>
                simp [hall_f j (by simp), ihj (fun k hk => hall_f k (by simp [hk]))]
            omega
      exact aux (List.finRange m) (List.nodup_finRange m)
        (fun i j _ _ hne => hdisj x (by simp) i j hne)
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro hEq y hy
      simp only [List.length_cons] at hEq
      have hx_one : ((List.finRange m).map (fun i => if P i x then 1 else 0)).sum = 1 := by omega
      have hxs_eq : ((List.finRange m).map (fun i => xs.countP (P i))).sum = xs.length := by omega
      rcases List.mem_cons.mp hy with hyx | hy
      · subst hyx
        apply Classical.byContradiction
        intro hno
        have hzero : ((List.finRange m).map (fun i => if P i y then 1 else 0)).sum = 0 := by
          have hall : ∀ i ∈ List.finRange m, P i y = false := by
            intro i _
            cases hPix : P i y with
            | false => rfl
            | true => exact False.elim (hno ⟨i, hPix⟩)
          generalize hL : List.finRange m = Is at hall ⊢
          clear hL
          induction Is with
          | nil => simp
          | cons i is ihi =>
            simp [hall i (by simp), ihi (fun k hk => hall k (by simp [hk]))]
        omega
      · exact ih_eq hxs_eq y hy

/-- **Bollobás's Two Families Theorem (1965)** + exact permutation-covering at equality. -/
theorem bollobas_bound_and_cover {N m a b : Nat}
    (D B : Fin m → Fin N → Bool)
    (hD : ∀ i, card (D i) = a)
    (hB : ∀ i, card (B i) = b)
    (hdisj : ∀ i, disjoint (D i) (B i))
    (hcross : ∀ i j, i ≠ j → ∃ x, D i x = true ∧ B j x = true) :
    m ≤ choose (a + b) a ∧
    (m = choose (a + b) a →
      ∀ π : List (Fin N), π.Perm (List.finRange N) → ∃ i : Fin m, precedes (D i) (B i) π = true) := by
  let U := List.finRange N
  let L := perms U
  have hnd : U.Nodup := List.nodup_finRange N
  have hPdisj : ∀ π ∈ L, ∀ i j : Fin m, i ≠ j →
      ¬ (precedes (D i) (B i) π = true ∧ precedes (D j) (B j) π = true) := by
    intro π hπ i j hne
    exact precedes_disjoint_of_cross (D i) (B i) (D j) (B j)
      (hdisj i) (hcross i j hne) (hcross j i hne.symm) π ((mem_perms_iff U π).mp hπ)
  have ⟨hsum_le, hsum_eq⟩ := sum_countP_le_and_eq L (fun i => precedes (D i) (B i)) hPdisj
  have hterm : ∀ i : Fin m, L.countP (precedes (D i) (B i)) * choose (a + b) a = fact N := by
    intro i
    have h := countP_precedes_mul_choose U hnd (D i) (B i) (fun x _ => hdisj i x)
    have hDa : U.countP (D i) = a := hD i
    have hBb : U.countP (B i) = b := hB i
    have hUlen : U.length = N := List.length_finRange
    rw [hDa, hBb, hUlen] at h
    exact h
  have hmul_sum :
      ((List.finRange m).map (fun i => L.countP (precedes (D i) (B i)))).sum * choose (a + b) a =
      m * fact N := by
    have aux : ∀ (Is : List (Fin m)),
        (Is.map (fun i => L.countP (precedes (D i) (B i)))).sum * choose (a + b) a =
        Is.length * fact N := by
      intro Is
      induction Is with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, ih, hterm i]
        omega
    have h := aux (List.finRange m)
    simpa [List.length_finRange] using h
  have hLlen : L.length = fact N := by
    simp [L, perms_length, U, List.length_finRange]
  have hfac_pos : 0 < fact N := fact_pos N
  have hle_mul : m * fact N ≤ choose (a + b) a * fact N := by
    rw [← hmul_sum, ← hLlen, Nat.mul_comm (choose (a + b) a)]
    exact Nat.mul_le_mul_right (choose (a + b) a) hsum_le
  have hm_le : m ≤ choose (a + b) a := Nat.le_of_mul_le_mul_right hle_mul hfac_pos
  refine ⟨hm_le, ?_⟩
  intro hm_eq π hperm
  have hch_pos : 0 < choose (a + b) a := choose_pos (a + b) a (Nat.le_add_right a b)
  have hS_eq : ((List.finRange m).map (fun i => L.countP (precedes (D i) (B i)))).sum = L.length := by
    have h1 : ((List.finRange m).map (fun i => L.countP (precedes (D i) (B i)))).sum * choose (a + b) a =
              L.length * choose (a + b) a := by
      rw [hmul_sum, hm_eq, hLlen, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hch_pos h1
  exact hsum_eq hS_eq π ((mem_perms_iff U π).mpr hperm)

/-! ### Self-contained Adjacent-Swap Proof of Bollobás's Equality Characterization -/

/-- If swapping adjacent `(x, y)` breaks `precedes D B`, then `D x = true` and `B y = true`. -/
theorem swap_breaks_precedes {α : Type} (D B : α → Bool) (P Q : List α) (x y : α)
    (h1 : precedes D B (P ++ x :: y :: Q) = true)
    (h2 : precedes D B (P ++ y :: x :: Q) = false) :
    D x = true ∧ B y = true := by
  apply Classical.byContradiction
  intro hnot
  have htrue : precedes D B (P ++ y :: x :: Q) = true := by
    rw [precedes_iff_no_B_before_D]
    intro L1 v L2 u L3 hEq hBv
    cases hDu : D u with
    | false => rfl
    | true =>
      exfalso
      have hne_vu : ¬ (L1.length = P.length ∧ L2.length = 0) := by
        rintro ⟨hL1, hL2⟩
        have hL2_nil : L2 = [] := List.eq_nil_of_length_eq_zero hL2
        subst hL2_nil
        have hdrop := congrArg (List.drop P.length) hEq
        rw [List.drop_left] at hdrop
        have hdrop2 : (L1 ++ v :: [] ++ u :: L3).drop P.length = v :: u :: L3 := by
          have : L1 ++ v :: [] ++ u :: L3 = L1 ++ (v :: u :: L3) := by simp
          rw [this, ← hL1, List.drop_left]
        rw [hdrop2] at hdrop
        injection hdrop with hvy hrest
        injection hrest with hux _
        exact hnot ⟨hux ▸ hDu, hvy ▸ hBv⟩
      have hbad : ∃ A1 A2 A3, P ++ x :: y :: Q = A1 ++ v :: A2 ++ u :: A3 := by
        by_cases h1lt : L1.length < P.length
        · have hP1 : P = L1 ++ v :: P.drop (L1.length + 1) := by
            have htake := congrArg (List.take P.length) hEq
            rw [List.take_left] at htake
            have hlen1 : (L1 ++ v :: L2 ++ u :: L3).take P.length
                       = L1 ++ v :: (L2 ++ u :: L3).take (P.length - L1.length - 1) := by
              have : L1 ++ v :: L2 ++ u :: L3 = L1 ++ (v :: (L2 ++ u :: L3)) := by simp [List.append_assoc]
              rw [this, List.take_append, List.take_of_length_le (by omega)]
              have hk : P.length - L1.length = (P.length - L1.length - 1) + 1 := by omega
              rw [hk, List.take_succ_cons]
              simp only [Nat.add_sub_cancel]
            rw [hlen1] at htake
            have hdropP : P.drop (L1.length + 1) = (L2 ++ u :: L3).take (P.length - L1.length - 1) := by
              conv => lhs; rw [htake]
              have : L1 ++ v :: (L2 ++ u :: L3).take (P.length - L1.length - 1)
                   = (L1 ++ [v]) ++ (L2 ++ u :: L3).take (P.length - L1.length - 1) := by simp
              rw [this, List.drop_left' (by simp)]
            rw [hdropP]; exact htake
          have hrest_eq : P.drop (L1.length + 1) ++ y :: x :: Q = L2 ++ u :: L3 := by
            have hdrop := congrArg (List.drop (L1.length + 1)) hEq
            have hl : (P ++ y :: x :: Q).drop (L1.length + 1) = P.drop (L1.length + 1) ++ y :: x :: Q := by
              rw [List.drop_append_of_le_length (by omega)]
            have hr : (L1 ++ v :: L2 ++ u :: L3).drop (L1.length + 1) = L2 ++ u :: L3 := by
              have : L1 ++ v :: L2 ++ u :: L3 = (L1 ++ [v]) ++ (L2 ++ u :: L3) := by simp [List.append_assoc]
              rw [this, List.drop_left' (by simp)]
            rw [hl, hr] at hdrop; exact hdrop
          have hu_in : u ∈ P.drop (L1.length + 1) ++ x :: y :: Q := by
            have hperm_rest : (P.drop (L1.length + 1) ++ y :: x :: Q).Perm
                              (P.drop (L1.length + 1) ++ x :: y :: Q) :=
              List.Perm.append_left _ (List.Perm.swap x y Q)
            exact hperm_rest.mem_iff.mp (hrest_eq ▸ by simp)
          rcases List.append_of_mem hu_in with ⟨B1, B2, hB_eq⟩
          refine ⟨L1, B1, B2, ?_⟩
          conv => lhs; rw [hP1]
          simp only [List.append_assoc, List.cons_append]
          rw [hB_eq]
        · by_cases h1eq : L1.length = P.length
          · have hL2_pos : 0 < L2.length := by
              cases hL2 : L2.length with
              | zero => exact False.elim (hne_vu ⟨h1eq, hL2⟩)
              | succ _ => omega
            have hdrop := congrArg (List.drop P.length) hEq
            rw [List.drop_left] at hdrop
            have hr : (L1 ++ v :: L2 ++ u :: L3).drop P.length = v :: L2 ++ u :: L3 := by
              have : L1 ++ v :: L2 ++ u :: L3 = L1 ++ (v :: L2 ++ u :: L3) := by simp [List.append_assoc]
              rw [this, ← h1eq, List.drop_left]
            rw [hr] at hdrop
            injection hdrop with hvy hrest
            cases L2 with
            | nil => simp at hL2_pos
            | cons w ws =>
              injection hrest with hxw hQ_eq
              refine ⟨P ++ [x], ws, L3, ?_⟩
              rw [hvy, hQ_eq]
              simp [List.append_assoc]
          · by_cases h1eq2 : L1.length = P.length + 1
            · have hdrop := congrArg (List.drop (P.length + 1)) hEq
              have hl : (P ++ y :: x :: Q).drop (P.length + 1) = x :: Q := by
                have : P ++ y :: x :: Q = (P ++ [y]) ++ (x :: Q) := by simp
                rw [this, List.drop_left' (by simp)]
              have hr : (L1 ++ v :: L2 ++ u :: L3).drop (P.length + 1) = v :: L2 ++ u :: L3 := by
                have : L1 ++ v :: L2 ++ u :: L3 = L1 ++ (v :: L2 ++ u :: L3) := by simp [List.append_assoc]
                rw [this, ← h1eq2, List.drop_left]
              rw [hl, hr] at hdrop
              injection hdrop with hvx hQ_eq
              refine ⟨P, y :: L2, L3, ?_⟩
              rw [hvx, hQ_eq]
              simp [List.append_assoc]
            · have hdrop := congrArg (List.drop (P.length + 2)) hEq
              have hl : (P ++ y :: x :: Q).drop (P.length + 2) = Q := by
                have : P ++ y :: x :: Q = (P ++ [y, x]) ++ Q := by simp
                rw [this, List.drop_left' (by simp)]
              have hr : (L1 ++ v :: L2 ++ u :: L3).drop (P.length + 2)
                      = L1.drop (P.length + 2) ++ v :: L2 ++ u :: L3 := by
                have : L1 ++ v :: L2 ++ u :: L3 = L1 ++ (v :: L2 ++ u :: L3) := by simp [List.append_assoc]
                rw [this, List.drop_append_of_le_length (by omega)]
                simp [List.append_assoc]
              rw [hl, hr] at hdrop
              refine ⟨P ++ [x, y] ++ L1.drop (P.length + 2), L2, L3, ?_⟩
              rw [hdrop]
              simp [List.append_assoc]
      rcases hbad with ⟨A1, A2, A3, hbad_eq⟩
      have hfalse := (precedes_iff_no_B_before_D D B _).mp h1 A1 v A2 u A3 hbad_eq hBv
      rw [hDu] at hfalse; cases hfalse
  rw [htrue] at h2; cases h2

/-- Adjacent-swap invariance of `D_i ∪ B_i` under exact permutation covering! -/
theorem adjacent_swap_same_union {N m : Nat}
    (D B : Fin m → Fin N → Bool)
    (hdisj : ∀ i, disjoint (D i) (B i))
    (hcross : ∀ i j, i ≠ j → ∃ x, D i x = true ∧ B j x = true)
    (hcover : ∀ π : List (Fin N), π.Perm (List.finRange N) → ∃ i : Fin m, precedes (D i) (B i) π = true)
    (P Q : List (Fin N)) (x y : Fin N)
    (hperm : (P ++ x :: y :: Q).Perm (List.finRange N))
    (i j : Fin m)
    (hi : precedes (D i) (B i) (P ++ x :: y :: Q) = true)
    (hj : precedes (D j) (B j) (P ++ y :: x :: Q) = true) :
    ∀ z : Fin N, (D i z || B i z) = (D j z || B j z) := by
  have huniq : ∀ (π : List (Fin N)), π.Perm (List.finRange N) →
      ∀ a b : Fin m, precedes (D a) (B a) π = true → precedes (D b) (B b) π = true → a = b := by
    intro π hp a b ha hb
    apply Classical.byContradiction
    intro hne
    have hne' : a ≠ b := hne
    exact precedes_disjoint_of_cross (D a) (B a) (D b) (B b)
      (hdisj a) (hcross a b hne') (hcross b a hne'.symm) π hp ⟨ha, hb⟩
  have one_way : ∀ (x' y' : Fin N) (i' j' : Fin m),
      (P ++ x' :: y' :: Q).Perm (List.finRange N) →
      precedes (D i') (B i') (P ++ x' :: y' :: Q) = true →
      precedes (D j') (B j') (P ++ y' :: x' :: Q) = true →
      ∀ z : Fin N, D i' z = false → B i' z = false → D j' z = false ∧ B j' z = false := by
    intro x' y' i' j' hp hi' hj' z hDz hBz
    by_cases hij : i' = j'
    · subst hij; exact ⟨hDz, hBz⟩
    · have hp' : (P ++ y' :: x' :: Q).Perm (List.finRange N) :=
        (List.Perm.append_left P (List.Perm.swap x' y' Q)).trans hp
      have hi'_false : precedes (D i') (B i') (P ++ y' :: x' :: Q) = false := by
        cases h : precedes (D i') (B i') (P ++ y' :: x' :: Q) with
        | false => rfl
        | true => exact False.elim (hij (huniq _ hp' i' j' h hj'))
      have ⟨hDx', hBy'⟩ := swap_breaks_precedes (D i') (B i') P Q x' y' hi' hi'_false
      have hzx : z ≠ x' := fun h => by rw [h, hDx'] at hDz; cases hDz
      have hzy : z ≠ y' := fun h => by rw [h, hBy'] at hBz; cases hBz
      have hnd : (P ++ x' :: y' :: Q).Nodup := hp.nodup_iff.mpr (List.nodup_finRange N)
      have hz_in : z ∈ P ++ x' :: y' :: Q := hp.mem_iff.mpr (mem_finRange z)
      have hz_PQ : z ∈ P ∨ z ∈ Q := by
        rcases List.mem_append.mp hz_in with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h1 | h2
          · exact False.elim (hzx h1)
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact False.elim (hzy h3)
            · exact Or.inr h4
      have hPQ_disj : ∀ w ∈ P, w ∉ Q := by
        intro w hwP hwQ
        have hnd2 := List.nodup_append.mp hnd
        exact hnd2.2.2 w hwP w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hwQ)) rfl
      let P' := P.erase z
      let Q' := Q.erase z
      have herase_xy : (P ++ x' :: y' :: Q).erase z = P' ++ x' :: y' :: Q' := by
        dsimp only [P', Q']
        rcases hz_PQ with hzP | hzQ
        · have hz_notQ : z ∉ Q := hPQ_disj z hzP
          rw [List.erase_append_left _ hzP, List.erase_of_not_mem hz_notQ]
        · have hz_notP : z ∉ P := fun h => hPQ_disj z h hzQ
          rw [List.erase_append_right _ hz_notP, List.erase_of_not_mem hz_notP]
          simp [beq_false_of_ne hzx.symm, beq_false_of_ne hzy.symm]
      have herase_yx : (P ++ y' :: x' :: Q).erase z = P' ++ y' :: x' :: Q' := by
        dsimp only [P', Q']
        rcases hz_PQ with hzP | hzQ
        · have hz_notQ : z ∉ Q := hPQ_disj z hzP
          rw [List.erase_append_left _ hzP, List.erase_of_not_mem hz_notQ]
        · have hz_notP : z ∉ P := fun h => hPQ_disj z h hzQ
          rw [List.erase_append_right _ hz_notP, List.erase_of_not_mem hz_notP]
          simp [beq_false_of_ne hzx.symm, beq_false_of_ne hzy.symm]
      have hbase : (z :: (P' ++ x' :: y' :: Q')).Perm (List.finRange N) := by
        rw [← herase_xy]
        exact (List.perm_cons_erase hz_in).symm.trans hp
      let π1 := P' ++ x' :: y' :: z :: Q'
      let π2 := P' ++ z :: x' :: y' :: Q'
      let π3 := P' ++ y' :: x' :: z :: Q'
      let π4 := P' ++ z :: y' :: x' :: Q'
      let π5 := P' ++ y' :: z :: x' :: Q'
      have hp1 : π1.Perm (List.finRange N) := by
        have h1 : π1.Perm (z :: (P' ++ x' :: y' :: Q')) := by
          have : π1 = (P' ++ [x', y']) ++ z :: Q' := by simp [π1]
          rw [this]
          exact List.perm_middle.trans (by simp [List.append_assoc])
        exact h1.trans hbase
      have hp2 : π2.Perm (List.finRange N) :=
        List.perm_middle.trans hbase
      have hp3 : π3.Perm (List.finRange N) :=
        (List.Perm.append_left P' (List.Perm.swap x' y' (z :: Q'))).trans hp1
      have hp4 : π4.Perm (List.finRange N) := by
        have h1 : π4.Perm π2 := by
          have := List.Perm.append_left (P' ++ [z]) (List.Perm.swap x' y' Q')
          simpa [π2, π4, List.append_assoc] using this
        exact h1.trans hp2
      have hp5 : π5.Perm (List.finRange N) := by
        have h1 : π5.Perm π3 := by
          have := List.Perm.append_left (P' ++ [y']) (List.Perm.swap x' z Q')
          simpa [π3, π5, List.append_assoc] using this
        exact h1.trans hp3
      have hi_er : precedes (D i') (B i') (P' ++ x' :: y' :: Q') = true := by
        rw [← herase_xy, precedes_erase_outside (D i') (B i') z hDz hBz, hi']
      have hπ1_i : precedes (D i') (B i') π1 = true := by
        have : π1 = (P' ++ [x', y']) ++ z :: Q' := by simp [π1]
        rw [this, precedes_insert_outside (D i') (B i') z hDz hBz]
        simpa [List.append_assoc] using hi_er
      have hπ2_i : precedes (D i') (B i') π2 = true := by
        rw [precedes_insert_outside (D i') (B i') z hDz hBz]
        exact hi_er
      rcases hcover π3 hp3 with ⟨j1, hj1⟩
      rcases hcover π4 hp4 with ⟨k1, hk1⟩
      have hj1_ne : j1 ≠ i' := by
        intro h; subst h
        have hf := (precedes_iff_no_B_before_D (D j1) (B j1) π3).mp hj1 P' y' [] x' (z :: Q') (by simp [π3]) hBy'
        rw [hDx'] at hf; cases hf
      have hk1_ne : k1 ≠ i' := by
        intro h; subst h
        have hf := (precedes_iff_no_B_before_D (D k1) (B k1) π4).mp hk1 (P' ++ [z]) y' [] x' Q' (by simp [π4]) hBy'
        rw [hDx'] at hf; cases hf
      have hj1_π1_false : precedes (D j1) (B j1) π1 = false := by
        cases h : precedes (D j1) (B j1) π1 with
        | false => rfl
        | true => exact False.elim (hj1_ne (huniq π1 hp1 j1 i' h hπ1_i))
      have ⟨hDj1_y, hBj1_x⟩ := swap_breaks_precedes (D j1) (B j1) P' (z :: Q') y' x' hj1 hj1_π1_false
      have hDj1_z : D j1 z = false :=
        (precedes_iff_no_B_before_D (D j1) (B j1) π3).mp hj1 (P' ++ [y']) x' [] z Q' (by simp [π3]) hBj1_x
      have hDj1_x : D j1 x' = false := by
        have hd := hdisj j1 x'
        rw [hBj1_x] at hd
        cases h : D j1 x' <;> simp_all
      have hπ5_j1 : precedes (D j1) (B j1) π5 = true := by
        cases h : precedes (D j1) (B j1) π5 with
        | true => rfl
        | false =>
          have h1' : precedes (D j1) (B j1) ((P' ++ [y']) ++ x' :: z :: Q') = true := by
            simpa [π3, List.append_assoc] using hj1
          have h2' : precedes (D j1) (B j1) ((P' ++ [y']) ++ z :: x' :: Q') = false := by
            simpa [π5, List.append_assoc] using h
          have ⟨hbad, _⟩ := swap_breaks_precedes (D j1) (B j1) (P' ++ [y']) Q' x' z h1' h2'
          rw [hDj1_x] at hbad; cases hbad
      have hk1_π2_false : precedes (D k1) (B k1) π2 = false := by
        cases h : precedes (D k1) (B k1) π2 with
        | false => rfl
        | true => exact False.elim (hk1_ne (huniq π2 hp2 k1 i' h hπ2_i))
      have h4_eq : precedes (D k1) (B k1) ((P' ++ [z]) ++ y' :: x' :: Q') = true := by
        simpa [π4, List.append_assoc] using hk1
      have h2_eq : precedes (D k1) (B k1) ((P' ++ [z]) ++ x' :: y' :: Q') = false := by
        simpa [π2, List.append_assoc] using hk1_π2_false
      have ⟨hDk1_y, hBk1_x⟩ := swap_breaks_precedes (D k1) (B k1) (P' ++ [z]) Q' y' x' h4_eq h2_eq
      have hBk1_z : B k1 z = false := by
        cases h : B k1 z with
        | false => rfl
        | true =>
          have hf := (precedes_iff_no_B_before_D (D k1) (B k1) π4).mp hk1 P' z [] y' (x' :: Q') (by simp [π4]) h
          rw [hDk1_y] at hf; cases hf
      have hBk1_y : B k1 y' = false := by
        have hd := hdisj k1 y'
        rw [hDk1_y] at hd
        cases h : B k1 y' <;> simp_all
      have hπ5_k1 : precedes (D k1) (B k1) π5 = true := by
        cases h : precedes (D k1) (B k1) π5 with
        | true => rfl
        | false =>
          have ⟨_, hbad⟩ := swap_breaks_precedes (D k1) (B k1) P' (x' :: Q') z y' hk1 h
          rw [hBk1_y] at hbad; cases hbad
      have hjk : j1 = k1 := huniq π5 hp5 j1 k1 hπ5_j1 hπ5_k1
      have hBj1_z : B j1 z = false := hjk ▸ hBk1_z
      have hπ'_j1 : precedes (D j1) (B j1) (P ++ y' :: x' :: Q) = true := by
        rw [← precedes_erase_outside (D j1) (B j1) z hDj1_z hBj1_z (P ++ y' :: x' :: Q)]
        rw [herase_yx]
        have : π3 = (P' ++ [y', x']) ++ z :: Q' := by simp [π3]
        rw [this, precedes_insert_outside (D j1) (B j1) z hDj1_z hBj1_z] at hj1
        simpa [List.append_assoc] using hj1
      have hj1_eq_j : j1 = j' := huniq (P ++ y' :: x' :: Q) hp' j1 j' hπ'_j1 hj'
      rw [← hj1_eq_j]
      exact ⟨hDj1_z, hBj1_z⟩
  intro z
  have hp' : (P ++ y :: x :: Q).Perm (List.finRange N) :=
    (List.Perm.append_left P (List.Perm.swap x y Q)).trans hperm
  cases hDi : D i z <;> cases hBi : B i z
  · have ⟨h1, h2⟩ := one_way x y i j hperm hi hj z hDi hBi
    simp [h1, h2]
  · cases hDj : D j z <;> cases hBj : B j z
    · have ⟨h1, h2⟩ := one_way y x j i hp' hj hi z hDj hBj
      rw [h2] at hBi; cases hBi
    · rfl
    · rfl
    · rfl
  · cases hDj : D j z <;> cases hBj : B j z
    · have ⟨h1, h2⟩ := one_way y x j i hp' hj hi z hDj hBj
      rw [h1] at hDi; cases hDi
    · rfl
    · rfl
    · rfl
  · cases hDj : D j z <;> cases hBj : B j z
    · have ⟨h1, h2⟩ := one_way y x j i hp' hj hi z hDj hBj
      rw [h1] at hDi; cases hDi
    · rfl
    · rfl
    · rfl

/-- **Bollobás Equality Characterization Theorem (proved from first principles)**:
    If a uniform `(a, b)` Bollobás set-pair system on `Fin N` has size `m = C(a + b, a)`,
    there exists a ground subset `S0 : Fin N → Bool` such that:
    (1) `B i x = (S0 x && !(D i x))` for all `i : Fin m` and `x : Fin N`;
    (2) every `a`-subset `T ⊆ S0` equals `D j` for some `j : Fin m`. -/
theorem bollobas_equality {N m a b : Nat}
    (D B : Fin m → Fin N → Bool)
    (hD : ∀ i, card (D i) = a)
    (hB : ∀ i, card (B i) = b)
    (hdisj : ∀ i, disjoint (D i) (B i))
    (hcross : ∀ i j, i ≠ j → ∃ x, D i x = true ∧ B j x = true)
    (hm : m = choose (a + b) a) :
    ∃ S0 : Fin N → Bool,
      (∀ i x, B i x = (S0 x && !(D i x))) ∧
      (∀ T : Fin N → Bool, card T = a → subset T S0 → ∃ j : Fin m, ∀ x, D j x = T x) := by
  have hcover := (bollobas_bound_and_cover D B hD hB hdisj hcross).2 hm
  have hperm_inv : ∀ (L1 L2 : List (Fin N)), L1.Perm L2 →
      ∀ (P : List (Fin N)), (P ++ L1).Perm (List.finRange N) →
      ∀ (i j : Fin m),
        precedes (D i) (B i) (P ++ L1) = true →
        precedes (D j) (B j) (P ++ L2) = true →
        ∀ z, (D i z || B i z) = (D j z || B j z) := by
    intro L1 L2 hL
    induction hL with
    | nil =>
      intro P hp i j hi hj z
      have heq : i = j := by
        apply Classical.byContradiction
        intro hne
        have hne' : i ≠ j := hne
        exact precedes_disjoint_of_cross (D i) (B i) (D j) (B j)
          (hdisj i) (hcross i j hne') (hcross j i hne'.symm) (P ++ []) hp ⟨hi, hj⟩
      subst heq; rfl
    | @cons x l1 l2 _ ih =>
      intro P hp i j hi hj z
      have hp' : ((P ++ [x]) ++ l1).Perm (List.finRange N) := by simpa [List.append_assoc] using hp
      have hi' : precedes (D i) (B i) ((P ++ [x]) ++ l1) = true := by simpa [List.append_assoc] using hi
      have hj' : precedes (D j) (B j) ((P ++ [x]) ++ l2) = true := by simpa [List.append_assoc] using hj
      exact ih (P ++ [x]) hp' i j hi' hj' z
    | swap x y L =>
      intro P hp i j hi hj z
      exact adjacent_swap_same_union D B hdisj hcross hcover P L y x hp i j hi hj z
    | @trans l1 l2 l3 h12 h23 ih1 ih2 =>
      intro P hp i j hi hj z
      have hp2 : (P ++ l2).Perm (List.finRange N) :=
        (List.Perm.append_left P h12.symm).trans hp
      rcases hcover (P ++ l2) hp2 with ⟨k, hk⟩
      exact (ih1 P hp i k hi hk z).trans (ih2 P hp2 k j hk hj z)
  have hm_pos : 0 < m := hm ▸ choose_pos (a + b) a (Nat.le_add_right a b)
  let i0 : Fin m := ⟨0, hm_pos⟩
  let S0 : Fin N → Bool := fun x => D i0 x || B i0 x
  have hex_perm : ∀ i : Fin m, ∃ π : List (Fin N),
      π.Perm (List.finRange N) ∧ precedes (D i) (B i) π = true := by
    intro i
    let U := List.finRange N
    let π := U.filter (D i) ++ U.filter (fun x => !(D i x))
    have hperm_i : π.Perm U := by
      have aux : ∀ (M : List (Fin N)), (M.filter (D i) ++ M.filter (fun x => !(D i x))).Perm M := by
        intro M
        induction M with
        | nil => exact List.Perm.nil
        | cons w ws ih =>
          simp only [List.filter_cons]
          cases hDw : D i w with
          | true => simpa using List.Perm.cons w ih
          | false => simpa using List.perm_middle.trans (List.Perm.cons w ih)
      exact aux U
    have hprec_i : precedes (D i) (B i) π = true := by
      rw [precedes_iff_no_B_before_D]
      intro L1 v L2 u L3 hEq hBv
      have hv_notD : D i v = false := by
        have hd := hdisj i v
        rw [hBv] at hd
        cases h : D i v <;> simp_all
      have hv_not_left : v ∉ U.filter (D i) := by
        intro hv
        rw [List.mem_filter] at hv
        rw [hv_notD] at hv; cases hv.2
      have hv_idx : (U.filter (D i)).length ≤ L1.length := by
        apply Classical.byContradiction
        intro hlt
        have hlt' : L1.length < (U.filter (D i)).length := by omega
        have hget : (U.filter (D i) ++ U.filter (fun x => !(D i x)))[L1.length]'(by rw [List.length_append]; omega) =
                    (L1 ++ v :: L2 ++ u :: L3)[L1.length]'(by simp) := by
          congr 1
        rw [List.getElem_append_left hlt'] at hget
        have hr : (L1 ++ v :: L2 ++ u :: L3)[L1.length]'(by simp) = v := by
          simp [List.getElem_append_right (Nat.le_refl _)]
        rw [hr] at hget
        exact hv_not_left (hget ▸ List.getElem_mem hlt')
      have hdrop := congrArg (List.drop (U.filter (D i)).length) hEq
      rw [List.drop_left] at hdrop
      have hdrop2 : (L1 ++ v :: L2 ++ u :: L3).drop (U.filter (D i)).length
                  = L1.drop (U.filter (D i)).length ++ v :: L2 ++ u :: L3 := by
        have : L1 ++ v :: L2 ++ u :: L3 = L1 ++ (v :: L2 ++ u :: L3) := by simp [List.append_assoc]
        rw [this, List.drop_append_of_le_length hv_idx]
        simp [List.append_assoc]
      rw [hdrop2] at hdrop
      have hu_right : u ∈ U.filter (fun x => !(D i x)) := by rw [hdrop]; simp
      rw [List.mem_filter] at hu_right
      simpa using hu_right.2
    exact ⟨π, hperm_i, hprec_i⟩
  have hall_union : ∀ i x, (D i x || B i x) = S0 x := by
    intro i x
    rcases hex_perm i with ⟨πi, hpi, hpri⟩
    rcases hex_perm i0 with ⟨π0, hp0, hpr0⟩
    exact hperm_inv πi π0 (hpi.trans hp0.symm) [] hpi i i0 hpri hpr0 x
  have hB_comp : ∀ i x, B i x = (S0 x && !(D i x)) := by
    intro i x
    have hu := hall_union i x
    have hd := hdisj i x
    cases hDix : D i x <;> cases hBix : B i x <;> simp_all
  have hsurj : ∀ T : Fin N → Bool, card T = a → subset T S0 → ∃ j : Fin m, ∀ x, D j x = T x := by
    intro T hTa hTsub
    let U := List.finRange N
    let πT := U.filter T ++ U.filter (fun x => !T x)
    have hpermT : πT.Perm U := by
      have aux : ∀ (M : List (Fin N)), (M.filter T ++ M.filter (fun x => !T x)).Perm M := by
        intro M
        induction M with
        | nil => exact List.Perm.nil
        | cons w ws ih =>
          simp only [List.filter_cons]
          cases hTw : T w with
          | true => simpa using List.Perm.cons w ih
          | false => simpa using List.perm_middle.trans (List.Perm.cons w ih)
      exact aux U
    rcases hcover πT hpermT with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hT_le_Dj : ∀ x, T x = true → D j x = true := by
      intro x hTx
      cases hDjx : D j x with
      | true => rfl
      | false =>
        exfalso
        have hBjx : B j x = true := by
          rw [hB_comp j x, hTsub x hTx, hDjx]; rfl
        have hex_y : ∃ y : Fin N, D j y = true ∧ T y = false := by
          apply Classical.byContradiction
          intro hno
          have hsub : ∀ y : Fin N, D j y = true → T y = true := by
            intro y hDjy
            cases hTy : T y with
            | true => rfl
            | false => exact False.elim (hno ⟨y, hDjy, hTy⟩)
          have hlt : ∀ (M : List (Fin N)), x ∈ M → M.countP (D j) < M.countP T := by
            have hle_all : ∀ (W : List (Fin N)), W.countP (D j) ≤ W.countP T := by
              intro W
              induction W with
              | nil => exact Nat.zero_le _
              | cons z zs ihz =>
                simp only [List.countP_cons]
                by_cases hDz : D j z = true
                · have hTz := hsub z hDz
                  simp [hDz, hTz]; omega
                · have hDzf : D j z = false := by cases h : D j z <;> simp_all
                  by_cases hTz : T z = true <;> simp [hDzf, hTz] <;> omega
            intro M hxM
            induction M with
            | nil => cases hxM
            | cons w ws ih =>
              simp only [List.countP_cons]
              rcases List.mem_cons.mp hxM with rfl | hx_ws
              · have hle := hle_all ws
                simp [hDjx, hTx]; omega
              · have hlt' := ih hx_ws
                by_cases hDw : D j w = true
                · have hTw := hsub w hDw
                  simp [hDw, hTw]; omega
                · have hDwf : D j w = false := by cases h : D j w <;> simp_all
                  by_cases hTw : T w = true <;> simp [hDwf, hTw] <;> omega
          have hlt_all := hlt (List.finRange N) (mem_finRange x)
          have h1 : (List.finRange N).countP (D j) = a := hD j
          have h2 : (List.finRange N).countP T = a := hTa
          omega
        rcases hex_y with ⟨y, hDjy, hTy⟩
        have hx_left : x ∈ U.filter T := by rw [List.mem_filter]; exact ⟨mem_finRange x, hTx⟩
        have hy_right : y ∈ U.filter (fun w => !T w) := by
          rw [List.mem_filter]; exact ⟨mem_finRange y, by simp [hTy]⟩
        rcases List.append_of_mem hx_left with ⟨A1, A2, hA⟩
        rcases List.append_of_mem hy_right with ⟨B1, B2, hB⟩
        have hπ_eq : πT = A1 ++ x :: (A2 ++ B1) ++ y :: B2 := by
          simp only [πT, hA, hB, List.append_assoc, List.cons_append]
        have hf := (precedes_iff_no_B_before_D (D j) (B j) πT).mp hj A1 x (A2 ++ B1) y B2 hπ_eq hBjx
        rw [hDjy] at hf; cases hf
    intro x
    cases hTx : T x with
    | true => exact hT_le_Dj x hTx
    | false =>
      cases hDjx : D j x with
      | false => rfl
      | true =>
        exfalso
        have hlt : ∀ (M : List (Fin N)), x ∈ M → M.countP T < M.countP (D j) := by
          have hle_all : ∀ (W : List (Fin N)), W.countP T ≤ W.countP (D j) := by
            intro W
            induction W with
            | nil => exact Nat.zero_le _
            | cons z zs ihz =>
              simp only [List.countP_cons]
              by_cases hTz : T z = true
              · have hDz := hT_le_Dj z hTz
                simp [hTz, hDz]; omega
              · have hTzf : T z = false := by cases h : T z <;> simp_all
                by_cases hDz : D j z = true <;> simp [hTzf, hDz] <;> omega
          intro M hxM
          induction M with
          | nil => cases hxM
          | cons w ws ih =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hxM with rfl | hx_ws
            · have hle := hle_all ws
              simp [hTx, hDjx]; omega
            · have hlt' := ih hx_ws
              by_cases hTw : T w = true
              · have hDw := hT_le_Dj w hTw
                simp [hTw, hDw]; omega
              · have hTwf : T w = false := by cases h : T w <;> simp_all
                by_cases hDw : D j w = true <;> simp [hTwf, hDw] <;> omega
        have hlt_all := hlt (List.finRange N) (mem_finRange x)
        have h1 : (List.finRange N).countP (D j) = a := hD j
        have h2 : (List.finRange N).countP T = a := hTa
        omega
  exact ⟨S0, hB_comp, hsurj⟩

/-! ## Section 5: Complete Proof of Calbet's Conjecture (BCC 30.4) for ALL `a = 4, b ≥ 4` -/

theorem card_sdiff_add_inter {N : Nat} (A B : Fin N → Bool) :
    card (sdiff A B) + card (inter A B) = card A := by
  have aux : ∀ (M : List (Fin N)),
      M.countP (sdiff A B) + M.countP (inter A B) = M.countP A := by
    intro M
    induction M with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons, sdiff, inter]
      rcases Bool.eq_false_or_eq_true (A x) with hAx | hAx <;>
        rcases Bool.eq_false_or_eq_true (B x) with hBx | hBx <;>
        simp [hAx, hBx] <;> omega
  exact aux (List.finRange N)

theorem exists_of_not_subset {N : Nat} {X Y : Fin N → Bool} (h : ¬ subset X Y) :
    ∃ x : Fin N, X x = true ∧ Y x = false := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro x hXx
  cases hYx : Y x with
  | true => rfl
  | false => exact False.elim (hno ⟨x, hXx, hYx⟩)

/-- **MAIN THEOREM (Calbet's Conjecture / BCC 30.4 for ALL `a = 4, b ≥ 4`):**
    Let `b ≥ 4` and let `(A_i, B_i)_{i ∈ Fin m}` be pairs of subsets of a finite ground set `Fin N`
    satisfying:
      1. `|A_i| = 4`, `|B_i| = b`, and `|A_i ∩ B_i| = 2` for all `i`;
      2. `A_i ∩ B_j ⊈ A_k ∩ B_k` for all `i, j, k` with `i ≠ j`.
    Then `m ≤ calbetF 4 b = choose (b + 2) 2 - 1`. -/
theorem calbet_conjecture_a4 {N m b : Nat} (hb : 4 ≤ b)
    (A B : Fin m → Fin N → Bool)
    (hA : ∀ i, card (A i) = 4)
    (hB : ∀ i, card (B i) = b)
    (hAB : ∀ i, card (inter (A i) (B i)) = 2)
    (hcond : ∀ i j k : Fin m, i ≠ j → ¬ subset (inter (A i) (B j)) (inter (A k) (B k))) :
    m ≤ calbetF 4 b := by
  rw [calbetF_four_closed b hb]
  let C : Fin m → Fin N → Bool := fun i => inter (A i) (B i)
  let D : Fin m → Fin N → Bool := fun i => sdiff (A i) (B i)
  have hD_card : ∀ i, card (D i) = 2 := by
    intro i
    have h1 : card (D i) + card (inter (A i) (B i)) = card (A i) := card_sdiff_add_inter (A i) (B i)
    have h2 := hA i
    have h3 := hAB i
    omega
  have hD_disj : ∀ i, disjoint (D i) (B i) := by
    intro i x
    simp only [D, sdiff]
    cases A i x <;> cases B i x <;> rfl
  have hD_cross : ∀ i j : Fin m, i ≠ j → ∃ x, D i x = true ∧ B j x = true := by
    intro i j hne
    rcases exists_of_not_subset (hcond i j i hne) with ⟨x, hABj, hnotABi⟩
    simp only [inter, Bool.and_eq_true] at hABj
    simp only [inter, Bool.and_eq_false_iff] at hnotABi
    have hBix : B i x = false := by
      rcases hnotABi with h | h
      · rw [hABj.1] at h; cases h
      · exact h
    exact ⟨x, by simp [D, sdiff, hABj.1, hBix], hABj.2⟩
  have hbound : m ≤ choose (2 + b) 2 :=
    (bollobas_bound_and_cover D B hD_card hB hD_disj hD_cross).1
  have hcomm : 2 + b = b + 2 := Nat.add_comm 2 b
  rw [hcomm] at hbound
  have hne_eq : m ≠ choose (b + 2) 2 := by
    intro hm_eq
    have hm_eq' : m = choose (2 + b) 2 := hcomm.symm ▸ hm_eq
    rcases bollobas_equality D B hD_card hB hD_disj hD_cross hm_eq' with ⟨S0, hB_comp, hsurj⟩
    have hm_pos : 0 < m := hm_eq' ▸ choose_pos (2 + b) 2 (by omega)
    let i0 : Fin m := ⟨0, hm_pos⟩
    have hC_sub_S0 : ∀ i, subset (C i) S0 := by
      intro i x hCx
      simp only [C, inter, Bool.and_eq_true] at hCx
      have hBx := hCx.2
      rw [hB_comp i x, Bool.and_eq_true] at hBx
      exact hBx.1
    rcases hsurj (C i0) (hAB i0) (hC_sub_S0 i0) with ⟨i1, hi1⟩
    rcases hsurj (C i1) (hAB i1) (hC_sub_S0 i1) with ⟨i2, hi2⟩
    have h12_ne : i1 ≠ i2 := by
      intro heq
      subst heq
      have hall_false : ∀ x : Fin N, D i1 x = false := by
        intro x
        have hEq : (A i1 x && !B i1 x) = (A i1 x && B i1 x) := hi2 x
        change (A i1 x && !B i1 x) = false
        rcases Bool.eq_false_or_eq_true (A i1 x) with hAx | hAx <;>
          rcases Bool.eq_false_or_eq_true (B i1 x) with hBx | hBx <;>
          simp_all
      have hzero : card (D i1) = 0 := by
        simp only [card, List.countP_eq_zero]
        intro x _
        simp [hall_false x]
      have htwo := hD_card i1
      omega
    apply hcond i1 i2 i0 h12_ne
    intro x hmem
    simp only [inter, Bool.and_eq_true] at hmem
    have hBx2 := hmem.2
    rw [hB_comp i2 x, Bool.and_eq_true, Bool.not_eq_true', hi2 x] at hBx2
    have hCi1_false : C i1 x = false := hBx2.2
    simp only [C, inter, Bool.and_eq_false_iff] at hCi1_false
    have hBi1_false : B i1 x = false := by
      rcases hCi1_false with h | h
      · rw [hmem.1] at h; cases h
      · exact h
    have hDi1_true : D i1 x = true := by
      simp [D, sdiff, hmem.1, hBi1_false]
    change C i0 x = true
    rw [← hi1 x]
    exact hDi1_true
  omega

#print axioms calbet_conjecture_a4
#print axioms bollobas_equality
#print axioms calbetF_four_closed

end CalbetA4Cert
