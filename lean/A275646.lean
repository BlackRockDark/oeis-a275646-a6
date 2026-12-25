import Mathlib

/-!
# OEIS A275646: partitioning the n-cube into sets with mutual distance 1

`HasPartition n M` : the vertex set `{0,1}^n` can be partitioned into `M` (nonempty) parts such that
the Hamming distance between any two different parts is exactly 1.  `a(n)` is the largest such `M`.
Main result: `a(6) = 19` (theorem `a6`); `a0` to `a5` re-prove the known terms 1, 2, 3, 4, 8, 11.
All proofs are checked by the Lean kernel (no `native_decide`, no `sorry`).
-/

namespace A275646

/-- Vertices of the n-cube. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The Hamming distance between the sets `A` and `B` (least distance between members) is exactly 1. -/
def DistOne {n : ℕ} (A B : Finset (Cube n)) : Prop :=
  IsLeast {d | ∃ x ∈ A, ∃ y ∈ B, hammingDist x y = d} 1

/-- The n-cube has a partition into `M` nonempty parts with mutual distance exactly 1. -/
def HasPartition (n M : ℕ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset (Cube n)),
    P.parts.card = M ∧ ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → DistOne A B

/-- `a(n) = M` in OEIS A275646. -/
def IsTerm (n M : ℕ) : Prop := IsGreatest {M | HasPartition n M} M

/-! ## Upper bound (Blokhuis, Metsch, Moorhouse, Ahlswede, Bezrukov 1993, Prop. 2) -/

/-- flip one coordinate -/
def flip {n : ℕ} (x : Cube n) (i : Fin n) : Cube n := Function.update x i (!x i)

lemma eq_flip_of_dist_one {n : ℕ} {x y : Cube n} (h : hammingDist x y = 1) : ∃ i, y = flip x i := by
  unfold hammingDist at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    have : x j ≠ y j := by
      have : j ∈ ({j} : Finset (Fin n)) := Finset.mem_singleton_self j
      rw [← hi] at this
      simpa using this
    simp only [flip, Function.update_self]
    revert this; cases x j <;> cases y j <;> simp
  · have : ¬ (x j ≠ y j) := by
      intro hne
      have : j ∈ ({i} : Finset (Fin n)) := by rw [← hi]; simpa using hne
      exact hj (Finset.mem_singleton.mp this)
    simp only [flip, Function.update_of_ne hj]
    exact (not_not.mp this).symm

/-- A part with `s` vertices sees at most `s * n` other parts. -/
lemma card_le_of_part {n : ℕ} (P : Finpartition (Finset.univ : Finset (Cube n)))
    (hP : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → DistOne A B)
    {A : Finset (Cube n)} (hA : A ∈ P.parts) : P.parts.card ≤ A.card * n + 1 := by
  classical
  have key : P.parts.erase A ⊆
      (A ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => P.part (flip p.1 p.2)) := by
    intro B hB
    obtain ⟨hne, hBP⟩ := Finset.mem_erase.mp hB
    obtain ⟨x, hx, y, hy, hd⟩ := (hP A hA B hBP (Ne.symm hne)).1
    obtain ⟨i, rfl⟩ := eq_flip_of_dist_one hd
    refine Finset.mem_image.mpr ⟨(x, i), by simp [hx], ?_⟩
    exact P.part_eq_of_mem hBP hy
  have h1 := (Finset.card_le_card key).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hA] at h1
  omega

/-- If `M` parts are possible, some part has at most `2^n / M` vertices, so `M ≤ (2^n / M) * n + 1`. -/
theorem upper {n M : ℕ} (h : HasPartition n M) : M ≤ 2 ^ n / M * n + 1 := by
  classical
  obtain ⟨P, rfl, hP⟩ := h
  have hsum : ∑ A ∈ P.parts, A.card = 2 ^ n := by
    rw [P.sum_card_parts]; simp
  have hne : P.parts.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at hsum
    have h0 : 0 < 2 ^ n := by positivity
    simp only [Finset.sum_empty] at hsum
    omega
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image P.parts Finset.card hne
  have hle : P.parts.card * A.card ≤ 2 ^ n := by
    rw [← hsum, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hmin
  have hs : A.card ≤ 2 ^ n / P.parts.card :=
    (Nat.le_div_iff_mul_le (Finset.card_pos.mpr hne)).mpr (by rw [mul_comm]; exact hle)
  calc P.parts.card ≤ A.card * n + 1 := card_le_of_part P hP hA
    _ ≤ _ := by gcongr

/-! ## Lower bounds from explicit colourings -/

/-- vertex with binary code `k` (bit `i` of `k` is coordinate `i`) -/
def vert (n k : ℕ) : Cube n := fun i => k.testBit i

/-- A colouring `f` of the cube with `M` colours in which each two different colours are joined by an edge
gives a partition into `M` parts. -/
theorem of_colouring {n M : ℕ} (hM : 2 ≤ M) (f : Cube n → Fin M)
    (h : ∀ i j : Fin M, i < j → ∃ x y, f x = i ∧ f y = j ∧ hammingDist x y = 1) : HasPartition n M := by
  classical
  have hpair : ∀ i j : Fin M, i ≠ j → ∃ x y, f x = i ∧ f y = j ∧ hammingDist x y = 1 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact h i j h1
    · obtain ⟨x, y, hx, hy, hd⟩ := h j i h1
      exact ⟨y, x, hy, hx, by rw [hammingDist_comm]; exact hd⟩
  have hsurj : Function.Surjective f := by
    intro i
    have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.mpr hM
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x, _, hx, _⟩ := hpair i j hj.symm
    exact ⟨x, hx⟩
  let cls : Fin M → Finset (Cube n) := fun i => Finset.univ.filter (fun x => f x = i)
  have hcls : ∀ i x, x ∈ cls i ↔ f x = i := by intro i x; simp [cls]
  have hinj : Function.Injective cls := by
    intro i j hij
    obtain ⟨x, hx⟩ := hsurj i
    have : x ∈ cls j := by rw [← hij]; exact (hcls i x).mpr hx
    rw [← hx, (hcls j x).mp this]
  let P : Finpartition (Finset.univ : Finset (Cube n)) := Finpartition.ofExistsUnique
    (Finset.univ.image cls) (fun _ _ => Finset.subset_univ _)
    (by
      intro x _
      refine ⟨cls (f x), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (hcls _ _).mpr rfl⟩, ?_⟩
      rintro B ⟨hB, hxB⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      rw [(hcls i x).mp hxB])
    (by
      intro hbot
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbot
      obtain ⟨x, hx⟩ := hsurj i
      have : x ∈ cls i := (hcls i x).mpr hx
      rw [hi] at this; simp at this)
  have hparts : P.parts = Finset.univ.image cls := rfl
  refine ⟨P, ?_, ?_⟩
  · rw [hparts, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro A hA B hB hne
    rw [hparts] at hA hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    have hij : i ≠ j := fun h => hne (by rw [h])
    obtain ⟨x, y, hx, hy, hd⟩ := hpair i j hij
    refine ⟨⟨x, (hcls _ _).mpr hx, y, (hcls _ _).mpr hy, hd⟩, ?_⟩
    rintro d ⟨u, hu, w, hw, rfl⟩
    have : u ≠ w := by
      rintro rfl
      exact hij (((hcls _ _).mp hu).symm.trans ((hcls _ _).mp hw))
    exact hammingDist_pos.mpr this

/-- binary code of a vertex -/
def code {n : ℕ} (x : Cube n) : ℕ := ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

lemma dist_vert (n k : ℕ) (b : Fin n) : hammingDist (vert n k) (vert n (k ^^^ 2 ^ (b : ℕ))) = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨b, ?_⟩
  ext i
  simp only [vert, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : (b : ℕ) = i
  · have : i = b := Fin.ext h.symm
    subst this; simp
  · have h' : ¬ i = b := fun hh => h (by rw [hh])
    simp [h, h']

/-- Checking a colouring given as a list of `2^n` colours, indexed by vertex code. -/
theorem of_list {n M : ℕ} (hM : 2 ≤ M) (c : List ℕ)
    (hcode : ∀ k < 2 ^ n, code (vert n k) = k)
    (hc : ∀ i < M, ∀ j < i, ∃ k < 2 ^ n, ∃ b < n,
      k ^^^ 2 ^ b < 2 ^ n ∧ c.getD k 0 = j ∧ c.getD (k ^^^ 2 ^ b) 0 = i) : HasPartition n M := by
  have h0 : 0 < M := by omega
  refine of_colouring hM (fun x => ⟨c.getD (code x) 0 % M, Nat.mod_lt _ h0⟩) ?_
  intro j i hij
  obtain ⟨k, hk, b, hb, hk', h1, h2⟩ := hc i i.2 j hij
  refine ⟨vert n k, vert n (k ^^^ 2 ^ b), Fin.ext ?_, Fin.ext ?_, dist_vert n k ⟨b, hb⟩⟩
  · simp only [hcode k hk, h1]; exact Nat.mod_eq_of_lt j.2
  · simp only [hcode _ hk', h2]; exact Nat.mod_eq_of_lt i.2

/-- `a(0) = 1` -/
theorem a0 : IsTerm 0 1 := by
  refine ⟨⟨Finpartition.indiscrete (by simp), by simp, ?_⟩, fun M hM => ?_⟩
  · intro A hA B hB hne
    simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) hne
  · have h := upper hM
    simpa using h

/-- the 2 parts in dimension 1: entry `k` is the part of the vertex with code `k` -/
def w1 : List ℕ := [1, 0]

theorem lower1 : HasPartition 1 2 :=
  of_list (by norm_num) w1 (by decide +kernel) (by decide +kernel)

/-- `a(1) = 2` -/
theorem a1 : IsTerm 1 2 := by
  refine ⟨lower1, fun M hM => ?_⟩
  have h := upper hM
  by_contra hlt
  have hlt : 2 < M := not_le.mp hlt
  have h2 : 2 / M ≤ 2 / 3 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 / 3 = 0 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- the 3 parts in dimension 2: entry `k` is the part of the vertex with code `k` -/
def w2 : List ℕ := [1, 2, 0, 0]

theorem lower2 : HasPartition 2 3 :=
  of_list (by norm_num) w2 (by decide +kernel) (by decide +kernel)

/-- `a(2) = 3` -/
theorem a2 : IsTerm 2 3 := by
  refine ⟨lower2, fun M hM => ?_⟩
  have h := upper hM
  by_contra hlt
  have hlt : 3 < M := not_le.mp hlt
  have h2 : 4 / M ≤ 4 / 4 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 4 / 4 = 1 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- the 4 parts in dimension 3: entry `k` is the part of the vertex with code `k` -/
def w3 : List ℕ := [1, 0, 3, 2, 1, 2, 0, 3]

theorem lower3 : HasPartition 3 4 :=
  of_list (by norm_num) w3 (by decide +kernel) (by decide +kernel)

/-- `a(3) = 4` -/
theorem a3 : IsTerm 3 4 := by
  refine ⟨lower3, fun M hM => ?_⟩
  have h := upper hM
  by_contra hlt
  have hlt : 4 < M := not_le.mp hlt
  have h2 : 8 / M ≤ 8 / 5 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 8 / 5 = 1 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- the 8 parts in dimension 4: entry `k` is the part of the vertex with code `k` -/
def w4 : List ℕ := [3, 0, 2, 4, 7, 5, 0, 1, 4, 6, 7, 5, 1, 2, 6, 3]

theorem lower4 : HasPartition 4 8 :=
  of_list (by norm_num) w4 (by decide +kernel) (by decide +kernel)

/-- `a(4) = 8` -/
theorem a4 : IsTerm 4 8 := by
  refine ⟨lower4, fun M hM => ?_⟩
  have h := upper hM
  by_contra hlt
  have hlt : 8 < M := not_le.mp hlt
  have h2 : 16 / M ≤ 16 / 9 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 16 / 9 = 1 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- the 11 parts in dimension 5: entry `k` is the part of the vertex with code `k` -/
def w5 : List ℕ := [6, 3, 1, 9, 5, 0, 1, 9, 4, 0, 2, 6, 7, 5, 4, 10, 7, 1, 0, 8, 3, 10, 8, 7, 5, 2, 9, 4, 6, 8, 3, 2]

theorem lower5 : HasPartition 5 11 :=
  of_list (by norm_num) w5 (by decide +kernel) (by decide +kernel)

/-- `a(5) = 11` -/
theorem a5 : IsTerm 5 11 := by
  refine ⟨lower5, fun M hM => ?_⟩
  have h := upper hM
  by_contra hlt
  have hlt : 11 < M := not_le.mp hlt
  have h2 : 32 / M ≤ 32 / 12 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 32 / 12 = 2 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- the 19 parts in dimension 6: entry `k` is the part of the vertex with code `k` -/
def w6 : List ℕ := [8, 0, 12, 6, 6, 18, 5, 14, 8, 8, 7, 15, 9, 3, 17, 1, 18, 17, 1, 2, 11, 12, 10, 10, 5, 11, 16, 14, 1, 7, 6, 13, 10, 10, 18, 4, 7, 9, 7, 12, 16, 17, 4, 4, 0, 13, 14, 8, 12, 3, 0, 5, 2, 16, 0, 15, 13, 15, 11, 9, 4, 18, 3, 2]

theorem lower6 : HasPartition 6 19 :=
  of_list (by norm_num) w6 (by decide +kernel) (by decide +kernel)

/-- `a(6) = 19` -/
theorem a6 : IsTerm 6 19 := by
  refine ⟨lower6, fun M hM => ?_⟩
  have h := upper hM
  by_contra hlt
  have hlt : 19 < M := not_le.mp hlt
  have h2 : 64 / M ≤ 64 / 20 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 64 / 20 = 3 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

end A275646

#print axioms A275646.a0
#print axioms A275646.a1
#print axioms A275646.a2
#print axioms A275646.a3
#print axioms A275646.a4
#print axioms A275646.a5
#print axioms A275646.a6
