import Mathlib

/-!
# OEIS A275646: partitioning the n-cube into sets with mutual distance 1

`HasPartition n M` : the vertex set `{0,1}^n` can be partitioned into `M` (nonempty) parts such that
the Hamming distance between any two different parts is exactly 1.  `a(n)` is the largest such `M`.
Main results: `a(6) = 19` (theorem `a6`), `a(7) = 29` (theorem `a7`), `a(8) = 42` (theorem `a8`) and
`a(9) = 64` (theorem `a9`); `a0` to `a5` re-prove the known terms 1, 2, 3, 4, 8, 11.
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


/-! ## Dimensions 7 to 9: the colouring and one joining edge per pair are packed into natural numbers -/

/-- `k`-th base-`2^w` digit of `N` -/
def dig (w N k : ℕ) : ℕ := (N >>> (w * k)) % 2 ^ w

/-- As `of_list`, with colours `dig 8 C k` and, for `j < i`, the edge `dig w E (i*(i-1)/2+j) = 16*k+b`
from vertex `k` (part `j`) to vertex `k xor 2^b` (part `i`). -/
theorem of_packed {n M : ℕ} (w : ℕ) (hM : 2 ≤ M) (C E : ℕ)
    (hcode : ∀ k < 2 ^ n, code (vert n k) = k)
    (hc : ∀ i < M, ∀ j < i,
      let e := dig w E (i * (i - 1) / 2 + j)
      e / 16 < 2 ^ n ∧ e % 16 < n ∧ (e / 16) ^^^ 2 ^ (e % 16) < 2 ^ n ∧
        dig 8 C (e / 16) = j ∧ dig 8 C ((e / 16) ^^^ 2 ^ (e % 16)) = i) : HasPartition n M := by
  have h0 : 0 < M := by omega
  refine of_colouring hM (fun x => ⟨dig 8 C (code x) % M, Nat.mod_lt _ h0⟩) ?_
  intro j i hij
  obtain ⟨hk, hb, hk', h1, h2⟩ := hc i i.2 j hij
  generalize dig w E ((i : ℕ) * (i - 1) / 2 + j) = e at *
  refine ⟨vert n (e / 16), vert n ((e / 16) ^^^ 2 ^ (e % 16)), Fin.ext ?_, Fin.ext ?_,
    dist_vert n (e / 16) ⟨e % 16, hb⟩⟩
  · simp only [hcode _ hk, h1]; exact Nat.mod_eq_of_lt j.2
  · simp only [hcode _ hk', h2]; exact Nat.mod_eq_of_lt i.2

/-- the 29 parts in dimension 7: base-256 digit `k` is the part of the vertex with code `k` -/
def C7 : ℕ := 0x1c0d07160809170b09120a0318100c190a0f13010b050402190411150d111a1c0b07100e1403020f0c01060b050d03131a00051912081619070512151b0e1c1a0c15080a11020f180e000401031b101c0d14020e000a0c1206180718041b14191b09011706001a1c1314091117171a180816061c13101617151c0f161c151b1c
/-- one joining edge for each pair of parts -/
def E7 : ℕ := 0x101902041030820410201640b34526213105862c57e03f65f56f47737b27d10d04662355146833421a11142012621250930252151734b36267260524206353f55f62a31e00f44721b25342303303a31d13624831001310944422165044b26523153954216317145f46f51520f64731b14d16935165961d24e02420864904432105052836517215845c46327107836f37744a14752764d06607426856c54e11210456462e35062841427203902c36347117863c27727b32502705356663363a13443640900241621722851430a13965c65267137803c51e17b17d21b35366943355951d01a34462e50b14b11440a20505c57e12957823c61e40f07d00d24d26957435946c44e62e41744506500a30514267e63f05443c11e50f34762754616617443a26c33631704b41413146e62c12f02935f22a21e37b52521b65332315a05915663654b66530a05833755215765426f11510f27d41b44d56925102d66c02b56557220562c27e32906b52a17704a04715544d36647416865653667243914256303f25467541507b62561b56a36623333a03452b43935c05257165f12a57a34a67d55534d43523315921d61a45c27e42947856f01543d22550d36a26635a15906c14e55243f35433c47764a35e12744623513322d06c63603f46b36f67a20f55e52735302365a32d15622b25f37527753d14745515326965152d25602b16f27a17b45e05506a06917456845612b67713d07d35556a63567403a43432b07b05e65566a43555a53a61d31a27d60d16a53535a42d41d54e22714603545a22d35634e44d62325122d51d41a06655116815644e33346803402b35933461a66c21a5361

theorem lower7 : HasPartition 7 29 :=
  of_packed 12 (by norm_num) C7 E7 (by decide +kernel) (by decide +kernel)

theorem upper7 : ∀ M, HasPartition 7 M → M ≤ 29 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 29 < M := not_le.mp hlt
  have h2 : 128 / M ≤ 128 / 30 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 128 / 30 = 4 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- `a(7) = 29` -/
theorem a7 : IsTerm 7 29 := ⟨lower7, fun M hM => upper7 M hM⟩

/-! ## Dimension 8 -/

/-- the 42 parts in dimension 8: base-256 digit `k` is the part of the vertex with code `k` -/
def C8 : ℕ := 0x29040e0b0003100d101b1d0a07092021020119070527160e0c1217200f1025020c0e1b1e1d14152519132414062216010911081f0b0c1e00222512052304032624070f130920121e1116191a15291a260b1e14292224001a14022606201c0b040d161d18120426091b2629211c08230e1722182629180a021c071f0c26001028280d050f0f1c061f0118041511160e24111a1c1418250b1508070a2321172202030a020c1a0908200006260d171f0f010d23132412132100101e110524040327250e0817101814190a13210513271f0a0c1c17271a281b22161d28091b1e270f06121f231519282723282519010b1b03151d03082720070d21271d0106110529
/-- one joining edge for each pair of parts -/
def E8 : ℕ := 0x7f70b7833157bf6912ab5940ba3854ae19d3a24971a82b558a08f2b62b30ad0bc49b4021f73205fd1083df5cb6891f26925ec6a43010fe0104ef4042fb20649673f6aa71702813540a51d22230552e21132b01413a42d32711b13953651e36f48107b29047e08421226562405960945667d1a055f5883773821c076a7aa61c22820700a03142240e32e12312b51a13a32d07260f26c63304b6022e23200e81084ca51253012430c5091033015421103605041483156d579138e1941a35855b839d2872970b10b548d0e569e3d96a71d669b1454811512905540843a123079800c7864037c42755c105d3d04571bf71716173555871d34670547a41126e21406b0623e93681da14a5e65ce33b2e313e0f852f4a163739863d18661f5c41c22c15e00d03c844e1ab0635ba4783ae2f55a23dd3a81d718a55347217426c54d04b3b73472bd17109f55c4af4306bb20c6be0036443420411604505482c72074e471d04630e69311176e51439c73c5d167446c34a21e1ce7814e359004f05c6cb33752460c46611f3445c20c11602132576631a33527ae50e78762902b73848a28f09e4686da3d62c51ce6477203714085e75693652bb4926863d30eb6c24415600d01a91f10312c97051877236b451476b36202750f3d464d24b1734476e37902f83844695371f213d3096032340756413e04d05480785b810e2a20237b161a43a7e50d15b34a724a6e61023f93e367170815c2a11f445a1590be2a46c459a5fa6e02503484dc40577a1115b173868d3530725684393331c56ce18127c2716f878401263005a33d5ec51f1c434240d45d6501c822622e7230a843879c6626e95d94d43bc2b90025470201de1f865c7af0896985cd2665564441422c13a63ee6c802e3dd65b7b568d4e542700f0da03641e4456f71bd5fd39f1df2cb4f402410c1666d330127570d3a67040fb59726e6ed73a62d6723b356c04d59b36f1e267b03e47e22f06926535a5920860d367d4a01fa7a621378252b1d767672d2272d92394334e64b75f70516fd59f3df1696f41f22cd4095035014fe31005d7131a97b506b6533b611b66c1bc34b46f03b47b5e867e42f2a14f465a0591663a44347a035f2885ee7a903a13c2e921b0390d601e2b71f75bd3fd4546df31233035a6cd5ec0d323459a7102ef10445778f1722741ad53664b56f23b07b43e27e3ca6691892982cd6664565eb79a40d78817708237240f7ad7bc7c55735e275113e19f42f1af5657cf63d0662d373434250d5601136572d93a773671e7730f94517de69f02f3697374f27676be3d31eb19a2c14a64d00a966c23379b7b723b57c3e874f62f5690f47bb3597f361f23467500d1603133485d61b97b743b17c4de2547ca4af1f455a73d2ec7796c449a6fa5a60d02a924b04533b3bd03e34f1ca7fc63705a4cd7be15673414230d65d4135481457e22bd23e54f2e70cb75e6bb1cd36671f0c409a0c12a66ee3a944717b37114f52f6124377cf0673f37030440426412ef77728277b6fd24f3e74a15893bb7675f32797017c25c16e017775747157e15c5fc73042423d7f347917d0a07414606500fb77e6df0fc05e7983921be77937d7752107e03d06c855c3fc25e5cf70c20901f7444fe75f4887502486af75e1cf4677861a45c46c235f75d0047c81f43cf2927ec4794eb5a00101ef6130a935a2671097563342754105880776a95cd1f30a473449a1fa3884045fb66607957d69a30d05d2043824d35013fe60d2a65ee1822011a025f6a611345707534165d5046fb4fa2e067718265d1506573ee0c86575

theorem lower8 : HasPartition 8 42 :=
  of_packed 12 (by norm_num) C8 E8 (by decide +kernel) (by decide +kernel)

theorem upper8 : ∀ M, HasPartition 8 M → M ≤ 42 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 42 < M := not_le.mp hlt
  have h2 : 256 / M ≤ 256 / 43 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 256 / 43 = 5 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- `a(8) = 42` -/
theorem a8 : IsTerm 8 42 := ⟨lower8, fun M hM => upper8 M hM⟩

/-! ## Dimension 9 -/

/-- the 64 parts in dimension 9: base-256 digit `k` is the part of the vertex with code `k` -/
def C9 : ℕ := 0x221221c073e20342f1b1933181d013d2e2403390e2a1012173c253b142b2904160e0026241706252a3f122905383b110b330d340137321c180c0a212f0907310f39100426152a2d28253a052e3c1413223e1a020a1b1e0b312320373d1f191d0d37080b190c30023d35323e31360a09272606113928173a15122d14163f052c052c280e1306003c10383f0f3b2d272634350b081e330a1a1f3707233631302f1c23021a30211908363e01351f3d1e18141315242c10033f062b3c27293a0f39080c340d203507221d33301b092f32363b11172c0400282b032d382e2712160e29042a1311031538003a2b160f252e241a1b1c223223010d09211e0c1d18201f3d072f0d1b1932181c0c3e20093433023b16381429173c032b1012243900110e292e2b053b2a3f003806250e26030424310118220c0a202f341b37321d1c210b05273f2e142825103c2a2d3904062c261d0a31082320303d02351b1e360b372209193d1a35321e310b230c301f023e0d140f3c16051512063f173a26111013390f143a3b271038282d003c2c0e1539132f1e1f0237071936083e330a3d1a23341830360b3e010a1f1a3721193108351c27052d290f062b153a033f132428262c36201d1c333001090d21350718221b082e29252716032d1712282b112c2a2404163b120f2e003a2a2515380413170e111f320934211e071d223323012f0d0c1a
/-- one joining edge for each pair of parts (13 binary digits each) -/
def E9 : ℕ := 0xab3a754eb0db1238d00fa44c57c9265998ec6557caab526acfd65e0134f002dd2eb87506fa77122092e4a98405603b9551929a254cb0f5f90ff65b42fd5e04e860c1812211e6440c3120c9051740ef1c21b8c89742cbf09ab096546b42fc5a2749053ad555b015223abb6de2cdbe4bb295a2ae1541fc0bc4b2a05334a43f4c36cb5658ad193d49d461331ed71cad55f73578f5e1fe27a024c4dc7f237b8ea88c44fa82f9769628fba6c222051ca92e773392d022e9004a9670cb239023387ec2f4fb4568b11975825a03b22351de942471bf49cd66a38cb07e0fe85951c992a41fa3b34b9288d9badd766faedd646f70789310d4c22a03ad1aa86a60992f90bdcdf64620d08d40450f835c3a78db60c1d7e82ae10fee734cf9a54d2f1ab34f894a1fc08855fb7811d0cf08f8845dfc827d33893b4accf9251ab7e1cca8f9456aaa5a64fb303b89d03c44b607589e22881703db17b8f4cd3862aab257449056f933ddbec968434bb35bce08c0a69a3c7602892709b9a28257c21bbf1952ebc5706bd616caab285f9acc9d00a74aaa5e40fa1ec3768e91ac689b6b7b7d101c8cf52f31bdc5f17203a1b9cdb40df23c15c45a67e50724591f5efc451f2d4d6a2eaf61e33ed61ea9e7f9bcb443e01633f0decfaa52e0bb90704e70fc765a171722d3369fa7053b27d3168c49ccd89f150d15004f24c562eae59d8ef365caad8966aefd70d8ad630074620c050c08504f3420448886405703b41934a86d44cb8f5b90ca552ba7d5a04d8908a085a36248120e9630a9467f1089c21d2a9a852cb709ccea0944446d023c6460cc20e562e0793cf2a8d8a2bcc578bc2df80e945b02af0d6a04087392d85d678a05f4210b6c7ee130a2817fccf46803291186bfc418b001f369504c48e0cf744ec83807a09c22821a081cc52093e76036ad5e696c71a3a20d171bc1f686b1b96ce20b3264986aac749b33e5d5ad3547ea4902e457e312c0621be67803d8b4c82e310302a4e14aada5736bc157e4af75fb395dcd28cd5969c84a320ec08e1074fa03770ba0844a1089574bb1657849586b2b3583a60140694661c72c768518db8d8e3ce26205888bc66f2923c999629465f52badf14c7b4c72355042f641500304b4a1670524680b902a522b815059a7da415b059b08a81572ab85a94e4b5ef367c33459c1654708ca446a06b3ed123ce464d61f2c0ecb9623018eca621620b08cc845e84d411bb75faef4353c248dae0d127882aace7065531f054cad663d1af9cd08af06902f88a183ea485f1bec1c3ac835bba9fda408373cd19700b259011841a868e8bf759a3a1cd855518bb5bc2d449a02988ea26461b75abdf904a8b64ea3899e888414db2fb9d2d13812a94ec12666e81e994006255c32a454090cb146dd3aed69cb864973399ae8a1161b8cf894445934f95b046817a645a345e34aa70aa84a939c20e1679cd4cdf1ef7dc31015ceb1d52635f5858bdc4ec2d31cc20cc8e21fe42ce76b204172098c06217d1be225a88c7393d3d4e09e84c636f5c388e079e03d8ada26420684fc6724b26bfa0819a4af01021b8901c76231d04c8836b26458b095bd4fd451329edb1cdb67f7298480e03687a41b4ed61370fe1cd06d03f50199a19c5681645dbd39dcaee14a52dd1fbc80229f1f3c0c80f313389aa2f49b4668a9199e0004195326066a4fd288ae15296d1576d30b9574b7164232e59c8b0a066182e19300f005140cf9003188792789f0189690a229362e447eab46d3d2a8e76a273492b0c02c894cc73a7393eca139a56b497491c24434ea92b00ecd6e49806f13861dbe9b7427bb4dc5ae434d306bcf885a5149c26415e3c8352995cb366cd1f3b60d30ea8f609b489ba08b8589b9cd5206cb26046447842520e082213a6de0593ba9e19c0d86b00379c52f4b48aaee57c2eba7b8a2111729db730c0c8eb403e2a99a6626e35f29a0270eb225f0c4a485a32e7e5bdaa25636c7a6a0ab5192049502e0da4c7039d2b2976589c81471526600b441a517b5c9846add5ebad0df6ec4f5b82449486d64203902cd9206d137030e1ef1f60b41fd478e5e74c1b121fc6a13491220deeee7f49030080022c03650ccc0ce7c1144374d3c0ee85ff9f2cdb09261961c549b442e0db92f877662d1880591b5ec0b480a03d6a2caf71e3cd1138a9e6f9b79cc3e5193d8884cc4e62485c144c4230fc6822f3d722f3375623f95ac6dc159c7b47fe8ce40d02c48925b9026009a09e3701169084f4cf387832e954dab057f93bddd4a857534b335c5002b13946103607222971ae20fe67321bb2557509c5606b19d012b7a3c096f0a4e19851ca1d82504220a1990845904105c98846bcb0c5ff3bd1e00f6b5d02941062e0062a28cd25a02b32419fa0884272970d2809717c19e24f9980e644c825b1868d7a2bf82cc6923ac7e5b9d863a6df194851048262d3109015670906664be89a0a9f247ba295ed0c69566a0a22280480f18538c4e224073012c6407085e33ea1cb29c2533b825a8e0dc0f0091a14ed55671447c44c4be3dd8ae63dc49651920d9ff2c586d4a02121a9aa63133e978e8ea8ef9c64b6271c00ec040f7a41c2f580095ecca276520e173af39759174c84022a3aeb169c342263160f70fca443855b331f8883e4a9a1b9a06d5f67da43d342c5f775007e0905e31221f541c31e93a08b5233eecb52e22b9d3ed3f5e0ad1c89c31e01511b17e291735f1638b6c0430853ff5c6c8aa42c2ea5e6eec27d529895f4cf87969484d150bb038189c04827a1df9df0004d9a4b6a5a5870c5249ca128efe32b1231575612b792b800b42987645d7af11c7ce0f6a8ac0d4788fb787ba794be8282908e1cd1f0448910090cf404b2399e7d208dcf65724cd158efe6c6893825672723637c5ef27d822189855408c179dba4d948ac34fe2c39eb8f9b5a82a185187ba05dc1c230c78c15c1a3a3bc290500b671b568f35183fed9642dc8688b481e0c047ee844074c80742abe958dac9951ea7213ecc576faa40902501f30b02ec4264e58e81ae02260d401baa5592efc5506ad61ecafd90da0b44a3479861cbb620c2d0c6ff23d12008a4661b941c6295c4cdb541bb40ee8a683b0e9c2e500843984966d424830055808647c83db17f6bd91e998801a42f05e5a360c0e35a25506888150af2af8438ab82693811a19056e1675da53930cae17a535d13bcf08100925c0c900d3b61d941acc8b58f346912440409528d8bf240f35212be21a10e1d68fd4c6601254631c99d8b1c413ae31f7adbf4703420a086a21d590e20603390593b71040fed4ff8b387baa3e30790281863fc187195c4a81022ed38ad42cb84640b619dc2b4a425b77946e104160071420e1581048de9516ed148d37fc0b50766800414a0623c152c6b4f424cd2753485514a7e6bdb225a36be94a0b3515f86018511ab8a6673f29c8f65702f2b4153bc0a127797a88e804a07aa30041a4a043e770fa12111ee137913a0d2ee9136902c20e0845c22c80344cf1651a3af4dd66b2763601685b0e081869a9435a5593a806255dce8a73f25ed1128247f4b5053d6e0238206a02d230715619a8894c4e595b0a94d835520d20f03ec4003d08408050b83724323d76081d541b5dda2692071bc32cf506ae08394fcc1208875fa781a4e8a731c945d58c50f12a117e25abdf7a6b53d0e0be85083209838b7c77e43d81802ca306c14846878d7bfaef19a495d184938961e0fa0198a19a28bba45db5399cad2e5732dd1822b3c37b46a07560f331800d21ac9b478f2119d4e2393953a784be72d74621c929ed1c6f4384137a81c7be280840205c8b4841ceb046a3c6ab71840bed6ae80109c4ef81752485e32db14222755636e7a7472351f3e59a02e196613e15807f1765f02a146a4a574be25795f3a87db0ede3409ac897a0eb863fa9cd8051c60e79f145e71583fd9d1dfa6ab377423c0fe22d85771058bc6413044c04050448e3ef1009334d6d66528e10a4c6a7c69604c4062a1493c25c347872760c70c3a2838731a3864019f682273d15cc9f7562bf911058110a40a83feace5ee8d3c4e038608d89e8d1c4730e6be696daaca683b949672a4a145805069255d484a1d8a9c1861c619e88fe1eb37e2411f9ef9154fa2b19fcf4734592ccdd046c7f8b1d8d126831a5107202233c500be71cc8b9051837edef404e88f09185e0e046bc8b84bd201c09008dd38cda86e2a0350cec09744022c7c06e8853bd55e546820899844120f3e4ce2191b20c3051a263411661428d06b1408b2a2df8fac404ef64512da5c70f9d535212a2fe7bc0f692490b4ae22be1e7d596e5c6572ccd67efc172502fe0287493ffb339a2e53c600a301756cf37b627ed1ac2dc31043a0de09cb5710cf879e3c534fc6745fc38d66e2ef1fdaa92184877512e2ca0e114fc0126d6545b479634f9810241d9ed249f3b60594d648dc7de2fb5f305cb27136401583c12253e05256f495361b38af2830304951d97eab3693ae60c7211741a16352fec2046939b20b47dd6252e05828a2a6ff90e62f2c4e2598348924a5a4ee96f0c8c7ff7673b60a345ac40224a8124d0960d4554fbae1a6

theorem lower9 : HasPartition 9 64 :=
  of_packed 13 (by norm_num) C9 E9 (by decide +kernel) (by decide +kernel)

/-- In this colouring no edge of the 9-cube lies inside a part. -/
theorem proper9 : ∀ k < 512, ∀ b < 9, dig 8 C9 k ≠ dig 8 C9 (k ^^^ 2 ^ b) := by decide +kernel

theorem upper9 : ∀ M, HasPartition 9 M → M ≤ 64 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 64 < M := not_le.mp hlt
  have h2 : 512 / M ≤ 512 / 65 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 512 / 65 = 7 := by norm_num
  rw [h3] at h2
  norm_num at h
  omega

/-- `a(9) = 64` -/
theorem a9 : IsTerm 9 64 := ⟨lower9, fun M hM => upper9 M hM⟩

end A275646

#print axioms A275646.a0
#print axioms A275646.a1
#print axioms A275646.a2
#print axioms A275646.a3
#print axioms A275646.a4
#print axioms A275646.a5
#print axioms A275646.a6
#print axioms A275646.a7
#print axioms A275646.a8
#print axioms A275646.a9
#print axioms A275646.proper9
