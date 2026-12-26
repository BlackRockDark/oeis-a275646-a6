import Mathlib

/-!
# The achromatic number of the n-cube for small n

`cube n` is the graph of the n-cube: vertices `Fin n → Bool`, two of them adjacent when they differ in exactly
one coordinate.  `HasColouring n M`: there is a proper colouring of `cube n` with exactly `M` colours (every colour
is used) in which every two different colours meet on some edge.  `IsAchromatic n M`: `M` is the largest such number.
All proofs are checked by the Lean kernel (no `native_decide`, no `sorry`).
-/

namespace CubeAchromatic

/-- The graph of the n-cube. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- A proper colouring with exactly `M` colours in which every two different colours meet on an edge. -/
def HasColouring (n M : ℕ) : Prop :=
  ∃ C : (cube n).Coloring (Fin M), Function.Surjective C ∧
    ∀ i j : Fin M, i ≠ j → ∃ x y, (cube n).Adj x y ∧ C x = i ∧ C y = j

/-- `M` is the achromatic number of the n-cube. -/
def IsAchromatic (n M : ℕ) : Prop := IsGreatest {M | HasColouring n M} M

/-! ## Upper bound by counting -/

/-- flip one coordinate -/
def flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

lemma eq_flip_of_dist_one {n : ℕ} {x y : Fin n → Bool} (h : hammingDist x y = 1) : ∃ i, y = flip x i := by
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

/-- Some colour is used at most `2^n / M` times and meets at most `(2^n / M) * n` other colours. -/
theorem upper {n M : ℕ} (h : HasColouring n M) : M ≤ 2 ^ n / M * n + 1 := by
  classical
  obtain ⟨C, hs, hC⟩ := h
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · omega
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let cls : Fin M → Finset (Fin n → Bool) := fun i => Finset.univ.filter (fun x => C x = i)
  have hsum : ∑ i : Fin M, (cls i).card = 2 ^ n := by
    have := Finset.card_eq_sum_card_fiberwise (f := C) (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (Fin M))) (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [← this]; simp
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin M)) (fun i => (cls i).card)
    Finset.univ_nonempty
  have hle : M * (cls i).card ≤ 2 ^ n := by
    rw [← hsum]
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin M)) (fun i => (cls i).card) _ hmin
    simpa using this
  have hsize : (cls i).card ≤ 2 ^ n / M := (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact hle)
  have key : (Finset.univ : Finset (Fin M)).erase i ⊆
      ((cls i) ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => C (flip p.1 p.2)) := by
    intro j hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨x, y, hxy, hx, hy⟩ := hC i j hne
    obtain ⟨b, rfl⟩ := eq_flip_of_dist_one hxy
    exact Finset.mem_image.mpr ⟨(x, b), by simp [cls, hx], hy⟩
  have h1 := (Finset.card_le_card key).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : (cls i).card * n ≤ 2 ^ n / M * n := Nat.mul_le_mul_right _ hsize
  omega

/-! ## Lower bounds from explicit colourings -/

/-- vertex with binary code `k` (bit `i` of `k` is coordinate `i`) -/
def vert (n k : ℕ) : Fin n → Bool := fun i => k.testBit i

/-- binary code of a vertex -/
def code {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

/-- `k`-th base-`2^w` digit -/
def dig (w N k : ℕ) : ℕ := (N >>> (w * k)) % 2 ^ w

lemma flip_vert (n k : ℕ) (b : Fin n) : flip (vert n k) b = vert n (k ^^^ 2 ^ (b : ℕ)) := by
  funext i
  unfold flip
  by_cases h : i = b
  · subst h
    simp [vert, Nat.testBit_xor]
  · have h' : ¬ (b : ℕ) = i := fun hh => h (Fin.ext hh.symm)
    simp [vert, Function.update_of_ne h, Nat.testBit_xor, h']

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

/-- every vertex has a code below `2^n` -/
lemma exists_code {n : ℕ} (hcode : ∀ k < 2 ^ n, code (vert n k) = k) (x : Fin n → Bool) :
    ∃ k < 2 ^ n, vert n k = x := by
  have hinj : Function.Injective (fun k : Fin (2 ^ n) => vert n k) := by
    intro a b hab
    have := congrArg code hab
    simp only [hcode _ a.2, hcode _ b.2] at this
    exact Fin.ext this
  have hbij := (Fintype.bijective_iff_injective_and_card (fun k : Fin (2 ^ n) => vert n k)).mpr
    ⟨hinj, by simp⟩
  obtain ⟨k, hk⟩ := hbij.2 x
  exact ⟨k, k.2, hk⟩

/-- Checking a colouring packed into natural numbers: vertex `k` has colour `dig 8 C k`; `hp` says that no edge joins
two vertices of one colour, `hc` gives for `j < i` an edge `dig 13 E (i*(i-1)/2+j) = 16*k+b` from vertex `k` (colour `j`)
to vertex `k xor 2^b` (colour `i`). -/
theorem of_packed {n M : ℕ} (hM : 2 ≤ M) (C E : ℕ)
    (hcode : ∀ k < 2 ^ n, code (vert n k) = k)
    (hp : ∀ k < 2 ^ n, ∀ b < n, dig 8 C k < M ∧ k ^^^ 2 ^ b < 2 ^ n ∧ dig 8 C k ≠ dig 8 C (k ^^^ 2 ^ b))
    (hc : ∀ i < M, ∀ j < i,
      let e := dig 13 E (i * (i - 1) / 2 + j)
      e / 16 < 2 ^ n ∧ e % 16 < n ∧ (e / 16) ^^^ 2 ^ (e % 16) < 2 ^ n ∧
        dig 8 C (e / 16) = j ∧ dig 8 C ((e / 16) ^^^ 2 ^ (e % 16)) = i) : HasColouring n M := by
  have h0 : 0 < M := by omega
  let f : (Fin n → Bool) → Fin M := fun x => ⟨dig 8 C (code x) % M, Nat.mod_lt _ h0⟩
  have hf : ∀ x y, (cube n).Adj x y → f x ≠ f y := by
    intro x y hxy hfxy
    obtain ⟨b, rfl⟩ := eq_flip_of_dist_one hxy
    obtain ⟨k, hk, rfl⟩ := exists_code hcode x
    obtain ⟨h1, h2, h3⟩ := hp k hk b b.2
    have h4 := (hp _ h2 b b.2).1
    have h5 : dig 8 C k % M = dig 8 C (k ^^^ 2 ^ (b : ℕ)) % M := by
      have := congrArg Fin.val hfxy
      simpa only [f, flip_vert, hcode k hk, hcode _ h2] using this
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h4] at h5
    exact h3 h5
  have hlt : ∀ i j : Fin M, j < i → ∃ x y, (cube n).Adj x y ∧ f x = j ∧ f y = i := by
    intro i j hij
    obtain ⟨hk, hb, hk', h1, h2⟩ := hc i i.2 j hij
    generalize dig 13 E ((i : ℕ) * (i - 1) / 2 + j) = e at *
    refine ⟨vert n (e / 16), vert n ((e / 16) ^^^ 2 ^ (e % 16)), dist_vert n (e / 16) ⟨e % 16, hb⟩,
      Fin.ext ?_, Fin.ext ?_⟩
    · simp only [f, hcode _ hk, h1]; exact Nat.mod_eq_of_lt j.2
    · simp only [f, hcode _ hk', h2]; exact Nat.mod_eq_of_lt i.2
  have hne : ∀ i j : Fin M, i ≠ j → ∃ x y, (cube n).Adj x y ∧ f x = i ∧ f y = j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt j i h
    · obtain ⟨x, y, hxy, hx, hy⟩ := hlt i j h
      exact ⟨y, x, hxy.symm, hy, hx⟩
  refine ⟨SimpleGraph.Coloring.mk f (fun {x y} h => hf x y h), ?_, hne⟩
  intro i
  have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.mpr hM
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, _, _, hx, _⟩ := hne i j hj.symm
  exact ⟨x, hx⟩

/-! ## The colourings and the values -/


/-! ### Dimension 1 -/
/-- colours of the 2 vertices of the 1-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C1 : ℕ := 0x100
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E1 : ℕ := 0x0

theorem lower1 : HasColouring 1 2 :=
  of_packed (by norm_num) C1 E1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 2 -/
/-- colours of the 4 vertices of the 2-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C2 : ℕ := 0x10100
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E2 : ℕ := 0x0

theorem lower2 : HasColouring 2 2 :=
  of_packed (by norm_num) C2 E2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 3 -/
/-- colours of the 8 vertices of the 3-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C3 : ℕ := 0x1020303020100
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E3 : ℕ := 0x400110010048002000

theorem lower3 : HasColouring 3 4 :=
  of_packed (by norm_num) C3 E3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 4 -/
/-- colours of the 16 vertices of the 4-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C4 : ℕ := 0x2040007070106050605040303020100
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E4 : ℕ := 0x4882081c203307902801a006002880c81e6013069038c082022050800c0800f0009034c040011001028c002000

theorem lower4 : HasColouring 4 8 :=
  of_packed (by norm_num) C4 E4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 5 -/
/-- colours of the 32 vertices of the 5-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C5 : ℕ := 0x509080300060601030a000207040a0800020901080407050605040302010100
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E5 : ℕ := 0x78c2001310c981902441700a080502a41d404906883e00530e083901800f104886483e20a00e000cc3060040ca020024017201a004c36606002885d006418007982840820e3011000c0800e200905502860c300100441e0000

theorem lower5 : HasColouring 5 11 :=
  of_packed (by norm_num) C5 E5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 6 -/
/-- colours of the 64 vertices of the 6-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C6 : ℕ := 0x1211100a0e12020006040e0c0d0a0f030f1012070c0d0b1105090c0f1102100604030d0e070205040b010811030812100805090b06010a0f000e070d090c0100
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E6 : ℕ := 0xf802002f11d80a904a629219183542a42c01b9864c3ea1310d28050702102042870c0882b31480f0406a150161080c4e43630f288802c23841780d4c3aa2521498f004c612116088001ca1831828e4802a0041a901144a00c204809841ea2c310109cc3083001c98284006041011031078a2650aa86d46e20e30c107847221640380ac018632006a054c0a03720c907c426a22305280085223c301804900aa0b51388d84604225051800412a0d00a88b146ea0e10f984c872816003a034824a2c405886506c4301112004c7040f102982cc4e036409a088802207202a02c81c01f4098068c2c407305a06443e41330d000480e22741b00c104420a000286003c839505101d43c01a10b28e143441631c18290700000

theorem lower6 : HasColouring 6 19 :=
  of_packed (by norm_num) C6 E6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 7 -/
/-- colours of the 128 vertices of the 7-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C7 : ℕ := 0x1501041606000a03120e191b17081519131908091b17010d15050b12140d171611181210140a08051614021a13160f060d1a06180411030b0718010c0c15090e1011130e0c050b0f1307111903021b0d1b0f0211191b140c09040600100a070f14030f1212071a010509170a1a0018130015100d18080e100b02040e160c1a17
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E7 : ℕ := 0xa8a2b008a9a80f867163199bc8c883521fa0b80ec23001408e4c4462730528850f683a425a8cc45a269107a9b942220000188398ac25360d89288b861d204993c08883950a31058b2c21528105c80a43352a806002400b53511810e202913781dc46a02331730f0c6043b432a0514d827211b09414cc67d33c19554fc82440a900cc84456308006d0be05c128b024418c4412411688d8a0a02381340cca4b60f30198fca0f23001c44c621043b90d541061d3021188c0426520a01054e402163d985c40a83362ab1a4cf484242b014c0c845f311a881878c62101001c8b466c439291d0a021763e81e08aa27e109318c8de67732518fd85ca4010608098ca279313b02888ea7b23301f443c80633f003c0a661b22f908d83a20953100a007285a00b316444267b50b992d03c02d234b03d0eec3511f8875478030521a0e482842743688d80a0c1753eb0cc85a818309097c4b801d01e2831076a6500a19b0cb241a026a1984faa1e12a9860848c3f01708f0418a2822409690d8c0a61b189507444b00f28b40fcc2430ea024018028524308804e40a11089358b0405319a0b543080f11e10c0c5063901109050b262102800e844c67862a906144840c3221120c2884103910d98a0866402812580c27e31228a1890a2263611c908e64d133112c8f0832134803d8722225208828c8e47b61d012cc6660622280490f2c27536991d84ac17402892400c04550798584b2a1a63d896044c47801921a50f4a6d01b289442e02600f181908a41220d21354b007d424a0b58d247a31290e944c81e2191060424658302a92485a64531200998f0a3230c31e9892206522b09046406953d0915024a7a2

theorem lower7 : HasColouring 7 28 :=
  of_packed (by norm_num) C7 E7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 8 -/
/-- colours of the 256 vertices of the 8-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C8 : ℕ := 0x11b17041d020a07190a0809060b031a1f08060b0403051e02050718091c1601000e141910031f1c0c0b090a1b02180d121d071605040611171a08151e0f1300001c18261e1422031a12100e2810092016200e070c121424240b0c280522260001130f1f15261b281124221a171c24040d192022281e16081d26180220060a010021270a23110629290f0d110213251b2504152313150d1f08270f19211d170001050b25071d2118031b192327251e120929171c1f27290c231621101a140e010125211027200c132328262712290f242914240d222123280e1125221526200100070311091b0d1405191718131a10060b151f0e1d1c1e0a0f1216040c080200
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E8 : ℕ := 0x3622510890dec2d11bb0ac8b283a325882599ce4c13818495eee585269118c1cc2e01c30cc0f42b273b009ccd2a48007a9f089e06747c39e40bc86e52ba9cc87e87f31a0a6847c6a87148091c542833343228016ed864c82dc82cae4649aa2453681871c20cdc4c8b203b32d10584a505308215622884561bcd94689035c2a114406a021a814806047b61220f587404b0288969014cd3721a190428afd72329a9484613619989987867645a39d4c7225d53e006d4ce05b33c9399cdc657239a8fc8fe22544b20dc544e2a310ba715148626491869d8cc8e35e80555c2c230549a7880ce2621e38c49686756529299502ab14012ab11044a317e32e090822015000b4ca862403f30849dee5152d19310ac41266e39608c280553688b90d645010e30f0462c2713a9295cba07c527a99cc3ca7932f09b81e2e7311f81fd05249521ea2c1c1aae8643aa488e0c9410b3b459262af336b2a40706aa14b8045c62027716029454c081458aa2155841055192401708e76102280c5624511099a0812afb726295848645500a331dc8c06d054b9ad066474522201d84e82c61ca3b1cf884f333a96d4f2217537095d0e663f33f90a811a09c45d882d5c4c9954a019190a815766308cd5286b655189856489d30638b0c72ea627cb2c4d104ac5412a8c008ab8042188094023a46cb944cc400a57f390d4aa8580269815846c2e2359aa9cf443c032a904832c3922e91f05c6e6722d89e54bca6e40ea9cd07e27f006bb0d90e4be40d2bc191ca85330b22484622e71c0aa88f4cb2118a2b551e2037531a045620ee6560a08146a9055c18054400a0404902d9b00996219b719a264d60299a85ba46b567a871db629d00601a4090a0f17ca93c9dc05b464a32ddd641d4739bfd0c060b1053b4d086e55268bb1c912e9b55d03044a00c8508b308082819455a3b08100e35440be11046cb36533a84026e035f9028034cc6347316058eccc13519094e48cf03d2b6d40eede447980cc1e4f910da3b94b60f332f13289b4efa07f918043481276e1161c9a0cc70712e893cab63642110d84a0c66819209e48081718008df0a8247312405b42d26700afc0246166688a4d88c89b10c09c84a0a7426d99d95bca1976b9359dec61b07720789e6a5e37e095c1a40ff0302058828ec70233b1048401305b025d56a2c22208b41406cd646a33d08048f83080b995204f1042238117e61410ab33101cedd04f20190e884453283784eaad752e9b50daaef510f1bcc82e0fc52b8b9d1fe66020a8015d88a18660a140c386b534eaab51a00484761a049aa4c567280409cc204478aa101c04bf102a1b55baa137679a5c822465220a9a4dae85d47c913c58a2cd776a05c5f801d373abfc4c00c4321130540ccc8222081c55a28f55593b15026e31440334192ce930203c50024e005fa0b94d600633d2111cca60c134900d41e0d440dbb1403c8ed751b9b89d4e8464f9300870aaa40e12c8d3acad20c82ac4bae0846a980999a810374b1b99702fa6200b7c466a7a30889d8882e69101a3c9d02c1b3629079d92617275bae1ce609f060009956440705a0a3d9560a647b313dc044cd108332c8082ea639b1011be83c53b08310ea04875339f0de8e8860f0b2402eeca10e83e9d3e6c0318aad00326a547931f19624f562db84019680466d00050804df213a9d500640f37b3ac5cce2e5741305d19461d769227c58022c5529b58c104f4633b2b01dac5e7021b68802c4006f80e541eed420d8bd5d58e79474ba4183a4d214fa3011ac00866a88081cac796519bad8aee011201b7cda824f6770ab19da0e667e20759a445f10fa354110ef803cbb991f8ef1300ba000006c542db3cd146ceb378b39c8be81f2669a09dcc66e775139dd0060016491799f84b8673897c83e0cb1483bc44e6e8010023280aece702f807cdb488474020009a465f30f8a008000005

theorem lower8 : HasColouring 8 42 :=
  of_packed (by norm_num) C8 E8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Dimension 9 -/
/-- colours of the 512 vertices of the 9-cube, one base-256 digit each (digit `k` for the vertex with code `k`) -/
def C9 : ℕ := 0x221221c073e20342f1b1933181d013d2e2403390e2a1012173c253b142b2904160e0026241706252a3f122905383b110b330d340137321c180c0a212f0907310f39100426152a2d28253a052e3c1413223e1a020a1b1e0b312320373d1f191d0d37080b190c30023d35323e31360a09272606113928173a15122d14163f052c052c280e1306003c10383f0f3b2d272634350b081e330a1a1f3707233631302f1c23021a30211908363e01351f3d1e18141315242c10033f062b3c27293a0f39080c340d203507221d33301b092f32363b11172c0400282b032d382e2712160e29042a1311031538003a2b160f252e241a1b1c223223010d09211e0c1d18201f3d072f0d1b1932181c0c3e20093433023b16381429173c032b1012243900110e292e2b053b2a3f003806250e26030424310118220c0a202f341b37321d1c210b05273f2e142825103c2a2d3904062c261d0a31082320303d02351b1e360b372209193d1a35321e310b230c301f023e0d140f3c16051512063f173a26111013390f143a3b271038282d003c2c0e1539132f1e1f0237071936083e330a3d1a23341830360b3e010a1f1a3721193108351c27052d290f062b153a033f132428262c36201d1c333001090d21350718221b082e29252716032d1712282b112c2a2404163b120f2e003a2a2515380413170e111f320934211e071d223323012f0d0c1a
/-- one joining edge for each pair of colours, 13 binary digits each -/
def E9 : ℕ := 0xab3a754eb0db1238d00fa44c57c9265998ec6557caab526acfd65e0134f002dd2eb87506fa77122092e4a98405603b9551929a254cb0f5f90ff65b42fd5e04e860c1812211e6440c3120c9051740ef1c21b8c89742cbf09ab096546b42fc5a2749053ad555b015223abb6de2cdbe4bb295a2ae1541fc0bc4b2a05334a43f4c36cb5658ad193d49d461331ed71cad55f73578f5e1fe27a024c4dc7f237b8ea88c44fa82f9769628fba6c222051ca92e773392d022e9004a9670cb239023387ec2f4fb4568b11975825a03b22351de942471bf49cd66a38cb07e0fe85951c992a41fa3b34b9288d9badd766faedd646f70789310d4c22a03ad1aa86a60992f90bdcdf64620d08d40450f835c3a78db60c1d7e82ae10fee734cf9a54d2f1ab34f894a1fc08855fb7811d0cf08f8845dfc827d33893b4accf9251ab7e1cca8f9456aaa5a64fb303b89d03c44b607589e22881703db17b8f4cd3862aab257449056f933ddbec968434bb35bce08c0a69a3c7602892709b9a28257c21bbf1952ebc5706bd616caab285f9acc9d00a74aaa5e40fa1ec3768e91ac689b6b7b7d101c8cf52f31bdc5f17203a1b9cdb40df23c15c45a67e50724591f5efc451f2d4d6a2eaf61e33ed61ea9e7f9bcb443e01633f0decfaa52e0bb90704e70fc765a171722d3369fa7053b27d3168c49ccd89f150d15004f24c562eae59d8ef365caad8966aefd70d8ad630074620c050c08504f3420448886405703b41934a86d44cb8f5b90ca552ba7d5a04d8908a085a36248120e9630a9467f1089c21d2a9a852cb709ccea0944446d023c6460cc20e562e0793cf2a8d8a2bcc578bc2df80e945b02af0d6a04087392d85d678a05f4210b6c7ee130a2817fccf46803291186bfc418b001f369504c48e0cf744ec83807a09c22821a081cc52093e76036ad5e696c71a3a20d171bc1f686b1b96ce20b3264986aac749b33e5d5ad3547ea4902e457e312c0621be67803d8b4c82e310302a4e14aada5736bc157e4af75fb395dcd28cd5969c84a320ec08e1074fa03770ba0844a1089574bb1657849586b2b3583a60140694661c72c768518db8d8e3ce26205888bc66f2923c999629465f52badf14c7b4c72355042f641500304b4a1670524680b902a522b815059a7da415b059b08a81572ab85a94e4b5ef367c33459c1654708ca446a06b3ed123ce464d61f2c0ecb9623018eca621620b08cc845e84d411bb75faef4353c248dae0d127882aace7065531f054cad663d1af9cd08af06902f88a183ea485f1bec1c3ac835bba9fda408373cd19700b259011841a868e8bf759a3a1cd855518bb5bc2d449a02988ea26461b75abdf904a8b64ea3899e888414db2fb9d2d13812a94ec12666e81e994006255c32a454090cb146dd3aed69cb864973399ae8a1161b8cf894445934f95b046817a645a345e34aa70aa84a939c20e1679cd4cdf1ef7dc31015ceb1d52635f5858bdc4ec2d31cc20cc8e21fe42ce76b204172098c06217d1be225a88c7393d3d4e09e84c636f5c388e079e03d8ada26420684fc6724b26bfa0819a4af01021b8901c76231d04c8836b26458b095bd4fd451329edb1cdb67f7298480e03687a41b4ed61370fe1cd06d03f50199a19c5681645dbd39dcaee14a52dd1fbc80229f1f3c0c80f313389aa2f49b4668a9199e0004195326066a4fd288ae15296d1576d30b9574b7164232e59c8b0a066182e19300f005140cf9003188792789f0189690a229362e447eab46d3d2a8e76a273492b0c02c894cc73a7393eca139a56b497491c24434ea92b00ecd6e49806f13861dbe9b7427bb4dc5ae434d306bcf885a5149c26415e3c8352995cb366cd1f3b60d30ea8f609b489ba08b8589b9cd5206cb26046447842520e082213a6de0593ba9e19c0d86b00379c52f4b48aaee57c2eba7b8a2111729db730c0c8eb403e2a99a6626e35f29a0270eb225f0c4a485a32e7e5bdaa25636c7a6a0ab5192049502e0da4c7039d2b2976589c81471526600b441a517b5c9846add5ebad0df6ec4f5b82449486d64203902cd9206d137030e1ef1f60b41fd478e5e74c1b121fc6a13491220deeee7f49030080022c03650ccc0ce7c1144374d3c0ee85ff9f2cdb09261961c549b442e0db92f877662d1880591b5ec0b480a03d6a2caf71e3cd1138a9e6f9b79cc3e5193d8884cc4e62485c144c4230fc6822f3d722f3375623f95ac6dc159c7b47fe8ce40d02c48925b9026009a09e3701169084f4cf387832e954dab057f93bddd4a857534b335c5002b13946103607222971ae20fe67321bb2557509c5606b19d012b7a3c096f0a4e19851ca1d82504220a1990845904105c98846bcb0c5ff3bd1e00f6b5d02941062e0062a28cd25a02b32419fa0884272970d2809717c19e24f9980e644c825b1868d7a2bf82cc6923ac7e5b9d863a6df194851048262d3109015670906664be89a0a9f247ba295ed0c69566a0a22280480f18538c4e224073012c6407085e33ea1cb29c2533b825a8e0dc0f0091a14ed55671447c44c4be3dd8ae63dc49651920d9ff2c586d4a02121a9aa63133e978e8ea8ef9c64b6271c00ec040f7a41c2f580095ecca276520e173af39759174c84022a3aeb169c342263160f70fca443855b331f8883e4a9a1b9a06d5f67da43d342c5f775007e0905e31221f541c31e93a08b5233eecb52e22b9d3ed3f5e0ad1c89c31e01511b17e291735f1638b6c0430853ff5c6c8aa42c2ea5e6eec27d529895f4cf87969484d150bb038189c04827a1df9df0004d9a4b6a5a5870c5249ca128efe32b1231575612b792b800b42987645d7af11c7ce0f6a8ac0d4788fb787ba794be8282908e1cd1f0448910090cf404b2399e7d208dcf65724cd158efe6c6893825672723637c5ef27d822189855408c179dba4d948ac34fe2c39eb8f9b5a82a185187ba05dc1c230c78c15c1a3a3bc290500b671b568f35183fed9642dc8688b481e0c047ee844074c80742abe958dac9951ea7213ecc576faa40902501f30b02ec4264e58e81ae02260d401baa5592efc5506ad61ecafd90da0b44a3479861cbb620c2d0c6ff23d12008a4661b941c6295c4cdb541bb40ee8a683b0e9c2e500843984966d424830055808647c83db17f6bd91e998801a42f05e5a360c0e35a25506888150af2af8438ab82693811a19056e1675da53930cae17a535d13bcf08100925c0c900d3b61d941acc8b58f346912440409528d8bf240f35212be21a10e1d68fd4c6601254631c99d8b1c413ae31f7adbf4703420a086a21d590e20603390593b71040fed4ff8b387baa3e30790281863fc187195c4a81022ed38ad42cb84640b619dc2b4a425b77946e104160071420e1581048de9516ed148d37fc0b50766800414a0623c152c6b4f424cd2753485514a7e6bdb225a36be94a0b3515f86018511ab8a6673f29c8f65702f2b4153bc0a127797a88e804a07aa30041a4a043e770fa12111ee137913a0d2ee9136902c20e0845c22c80344cf1651a3af4dd66b2763601685b0e081869a9435a5593a806255dce8a73f25ed1128247f4b5053d6e0238206a02d230715619a8894c4e595b0a94d835520d20f03ec4003d08408050b83724323d76081d541b5dda2692071bc32cf506ae08394fcc1208875fa781a4e8a731c945d58c50f12a117e25abdf7a6b53d0e0be85083209838b7c77e43d81802ca306c14846878d7bfaef19a495d184938961e0fa0198a19a28bba45db5399cad2e5732dd1822b3c37b46a07560f331800d21ac9b478f2119d4e2393953a784be72d74621c929ed1c6f4384137a81c7be280840205c8b4841ceb046a3c6ab71840bed6ae80109c4ef81752485e32db14222755636e7a7472351f3e59a02e196613e15807f1765f02a146a4a574be25795f3a87db0ede3409ac897a0eb863fa9cd8051c60e79f145e71583fd9d1dfa6ab377423c0fe22d85771058bc6413044c04050448e3ef1009334d6d66528e10a4c6a7c69604c4062a1493c25c347872760c70c3a2838731a3864019f682273d15cc9f7562bf911058110a40a83feace5ee8d3c4e038608d89e8d1c4730e6be696daaca683b949672a4a145805069255d484a1d8a9c1861c619e88fe1eb37e2411f9ef9154fa2b19fcf4734592ccdd046c7f8b1d8d126831a5107202233c500be71cc8b9051837edef404e88f09185e0e046bc8b84bd201c09008dd38cda86e2a0350cec09744022c7c06e8853bd55e546820899844120f3e4ce2191b20c3051a263411661428d06b1408b2a2df8fac404ef64512da5c70f9d535212a2fe7bc0f692490b4ae22be1e7d596e5c6572ccd67efc172502fe0287493ffb339a2e53c600a301756cf37b627ed1ac2dc31043a0de09cb5710cf879e3c534fc6745fc38d66e2ef1fdaa92184877512e2ca0e114fc0126d6545b479634f9810241d9ed249f3b60594d648dc7de2fb5f305cb27136401583c12253e05256f495361b38af2830304951d97eab3693ae60c7211741a16352fec2046939b20b47dd6252e05828a2a6ff90e62f2c4e2598348924a5a4ee96f0c8c7ff7673b60a345ac40224a8124d0960d4554fbae1a6

theorem lower9 : HasColouring 9 64 :=
  of_packed (by norm_num) C9 E9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upper1 : ∀ M, HasColouring 1 M → M ≤ 2 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 3 ≤ M := by omega
  have h2 : 2 ^ 1 / M ≤ 2 ^ 1 / 3 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 1 / 3 = 0 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 1 / M * 1 ≤ 0 * 1 := Nat.mul_le_mul_right _ h2
  omega

theorem upper3 : ∀ M, HasColouring 3 M → M ≤ 4 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 5 ≤ M := by omega
  have h2 : 2 ^ 3 / M ≤ 2 ^ 3 / 5 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 3 / 5 = 1 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 3 / M * 3 ≤ 1 * 3 := Nat.mul_le_mul_right _ h2
  omega

theorem upper4 : ∀ M, HasColouring 4 M → M ≤ 8 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 9 ≤ M := by omega
  have h2 : 2 ^ 4 / M ≤ 2 ^ 4 / 9 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 4 / 9 = 1 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 4 / M * 4 ≤ 1 * 4 := Nat.mul_le_mul_right _ h2
  omega

theorem upper5 : ∀ M, HasColouring 5 M → M ≤ 11 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 12 ≤ M := by omega
  have h2 : 2 ^ 5 / M ≤ 2 ^ 5 / 12 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 5 / 12 = 2 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 5 / M * 5 ≤ 2 * 5 := Nat.mul_le_mul_right _ h2
  omega

theorem upper6 : ∀ M, HasColouring 6 M → M ≤ 19 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 20 ≤ M := by omega
  have h2 : 2 ^ 6 / M ≤ 2 ^ 6 / 20 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 6 / 20 = 3 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 6 / M * 6 ≤ 3 * 6 := Nat.mul_le_mul_right _ h2
  omega

theorem upper7 : ∀ M, HasColouring 7 M → M ≤ 29 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 30 ≤ M := by omega
  have h2 : 2 ^ 7 / M ≤ 2 ^ 7 / 30 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 7 / 30 = 4 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 7 / M * 7 ≤ 4 * 7 := Nat.mul_le_mul_right _ h2
  omega

theorem upper8 : ∀ M, HasColouring 8 M → M ≤ 42 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 43 ≤ M := by omega
  have h2 : 2 ^ 8 / M ≤ 2 ^ 8 / 43 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 8 / 43 = 5 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 8 / M * 8 ≤ 5 * 8 := Nat.mul_le_mul_right _ h2
  omega

theorem upper9 : ∀ M, HasColouring 9 M → M ≤ 64 := by
  intro M hM
  have h := upper hM
  by_contra hlt
  have hlt : 65 ≤ M := by omega
  have h2 : 2 ^ 9 / M ≤ 2 ^ 9 / 65 := Nat.div_le_div_left hlt (by norm_num)
  have h3 : 2 ^ 9 / 65 = 7 := by norm_num
  rw [h3] at h2
  have h4 : 2 ^ 9 / M * 9 ≤ 7 * 9 := Nat.mul_le_mul_right _ h2
  omega

/-! ### Dimension 2: three colours are impossible although the count allows them -/
theorem upper2 : ∀ M, HasColouring 2 M → M ≤ 2 := by
  intro M hM
  have h := upper hM
  have h3 : M ≤ 3 := by
    by_contra hlt
    have hlt : 4 ≤ M := by omega
    have h2 : 2 ^ 2 / M ≤ 2 ^ 2 / 4 := Nat.div_le_div_left hlt (by norm_num)
    have h4 : 2 ^ 2 / M * 2 ≤ 2 ^ 2 / 4 * 2 := Nat.mul_le_mul_right _ h2
    omega
  by_contra hcon
  have : M = 3 := by omega
  subst this
  obtain ⟨C, _, hC⟩ := hM
  have key : ∀ f : (Fin 2 → Bool) → Fin 3, (∀ x y, hammingDist x y = 1 → f x ≠ f y) →
      ¬ ∀ i j : Fin 3, i ≠ j → ∃ x y, hammingDist x y = 1 ∧ f x = i ∧ f y = j := by decide +kernel
  exact key C (fun x y h => C.valid h) hC

/-- dimension 0: one vertex, one colour -/
theorem achromatic0 : IsAchromatic 0 1 := by
  constructor
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_, ?_, ?_⟩
    · intro x y h
      have : hammingDist x y = 1 := h
      rw [Subsingleton.elim x y, hammingDist_self] at this
      omega
    · intro i; exact ⟨fun _ => false, Subsingleton.elim _ _⟩
    · intro i j h; exact absurd (Subsingleton.elim i j) h
  · intro M hM
    have h := upper hM
    simpa using h

theorem achromatic1 : IsAchromatic 1 2 := ⟨lower1, fun M h => upper1 M h⟩
theorem achromatic2 : IsAchromatic 2 2 := ⟨lower2, fun M h => upper2 M h⟩
theorem achromatic3 : IsAchromatic 3 4 := ⟨lower3, fun M h => upper3 M h⟩
theorem achromatic4 : IsAchromatic 4 8 := ⟨lower4, fun M h => upper4 M h⟩
theorem achromatic5 : IsAchromatic 5 11 := ⟨lower5, fun M h => upper5 M h⟩
/-- the achromatic number of the 6-cube is 19 -/
theorem achromatic6 : IsAchromatic 6 19 := ⟨lower6, fun M h => upper6 M h⟩
/-- the achromatic number of the 8-cube is 42 -/
theorem achromatic8 : IsAchromatic 8 42 := ⟨lower8, fun M h => upper8 M h⟩
/-- the achromatic number of the 9-cube is 64 -/
theorem achromatic9 : IsAchromatic 9 64 := ⟨lower9, fun M h => upper9 M h⟩

/-- the achromatic number of the 7-cube exists and is 28 or 29 -/
theorem bounds7 : ∃ t, IsAchromatic 7 t ∧ 28 ≤ t ∧ t ≤ 29 := by
  classical
  by_cases h : HasColouring 7 29
  · exact ⟨29, ⟨h, fun M hM => upper7 M hM⟩, by norm_num, by norm_num⟩
  · refine ⟨28, ⟨lower7, fun M hM => ?_⟩, by norm_num, by norm_num⟩
    have h1 := upper7 M hM
    have h2 : M ≠ 29 := by rintro rfl; exact h hM
    show M ≤ 28
    omega

end CubeAchromatic

#print axioms CubeAchromatic.achromatic0
#print axioms CubeAchromatic.achromatic1
#print axioms CubeAchromatic.achromatic2
#print axioms CubeAchromatic.achromatic3
#print axioms CubeAchromatic.achromatic4
#print axioms CubeAchromatic.achromatic5
#print axioms CubeAchromatic.achromatic6
#print axioms CubeAchromatic.achromatic8
#print axioms CubeAchromatic.achromatic9
#print axioms CubeAchromatic.bounds7
