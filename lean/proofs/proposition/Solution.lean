import Target
import Mathlib

private theorem inside_rotated_rectangle {c s u v x y : ℝ}
    (hangle : c ^ 2 + s ^ 2 = 1)
    (hu : |c * x + s * y - u| ≤ 1 / 2)
    (hv : |c * y - s * x - v| ≤ 1 / 2) :
    insideUnit37327 (c * u - s * v) (s * u + c * v) c s x y := by
  unfold insideUnit37327
  have he₁ : c * (x - (c * u - s * v)) + s * (y - (s * u + c * v)) =
      c * x + s * y - u := by linear_combination -u * hangle
  have he₂ : c * (y - (s * u + c * v)) - s * (x - (c * u - s * v)) =
      c * y - s * x - v := by linear_combination -v * hangle
  rw [he₁, he₂]
  exact ⟨hu, hv⟩

private noncomputable def stairU (n i : ℕ) (c s : ℝ) : ℝ :=
  c * ((i : ℝ) + 1 / 2) + s * ((n : ℝ) - i)

private noncomputable def stairV (n i : ℕ) (c s : ℝ) : ℝ :=
  c * n - s / 2 - i

private theorem horizontal_strip {n i : ℕ} {c s e x y : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hwidth : 2 * (c + s) * e ≤ 1 - c)
    (hsmall : (n : ℝ) * |1 - c - s| + s + (c + s) * e ≤ 1 / 2)
    (hi : i ≤ n)
    (hx₀ : (i : ℝ) ≤ x) (hx₁ : x ≤ i + 1 + e)
    (hy₀ : (n : ℝ) - i ≤ y) (hy₁ : y ≤ n - i + e) :
    |c * x + s * y - stairU n i c s| ≤ 1 / 2 ∧
    |c * y - s * x - stairV n i c s| ≤ 1 / 2 := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hT : -((n : ℝ) * |1 - c - s|) ≤ (i : ℝ) * (1 - c - s) ∧
      (i : ℝ) * (1 - c - s) ≤ (n : ℝ) * |1 - c - s| := by
    have h := mul_le_mul_of_nonneg_right hi' (abs_nonneg (1 - c - s))
    have hbound : |(i : ℝ) * (1 - c - s)| ≤ (n : ℝ) * |1 - c - s| := by
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
    exact abs_le.mp hbound
  have hxlo := mul_le_mul_of_nonneg_left hx₀ hc
  have hxhi := mul_le_mul_of_nonneg_left hx₁ hc
  have hylo := mul_le_mul_of_nonneg_left hy₀ hs
  have hyhi := mul_le_mul_of_nonneg_left hy₁ hs
  have hxe := mul_le_mul_of_nonneg_left hx₀ hs
  have hxf := mul_le_mul_of_nonneg_left hx₁ hs
  have hye := mul_le_mul_of_nonneg_left hy₀ hc
  have hyf := mul_le_mul_of_nonneg_left hy₁ hc
  have hce := mul_nonneg hc he
  have hse := mul_nonneg hs he
  constructor <;> apply abs_le.mpr <;> dsimp [stairU, stairV] <;> constructor <;> nlinarith only
    [hwidth, hsmall, hT.1, hT.2, hxlo, hxhi, hylo, hyhi, hxe, hxf, hye, hyf, hs, hce, hse]

private theorem vertical_strip {n i : ℕ} {c s e x y : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hwidth : 2 * (c + s) * e ≤ 1 - c)
    (hsmall : (n : ℝ) * |1 - c - s| + s + (c + s) * e ≤ 1 / 2)
    (hslope : s ≤ c / 2) (hi : i < n)
    (hx₀ : (i : ℝ) + 1 ≤ x) (hx₁ : x ≤ i + 1 + e)
    (hy₀ : (n : ℝ) - (i + 1) ≤ y) (hy₁ : y ≤ n - i + e) :
    (|c * x + s * y - stairU n i c s| ≤ 1 / 2 ∧
      |c * y - s * x - stairV n i c s| ≤ 1 / 2) ∨
    (|c * x + s * y - stairU n (i + 1) c s| ≤ 1 / 2 ∧
      |c * y - s * x - stairV n (i + 1) c s| ≤ 1 / 2) := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
  have hj' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hleft := horizontal_strip hc hs he hwidth hsmall hi.le (by linarith) hx₁
    (by linarith) (le_refl ((n : ℝ) - i + e))
  have hright := horizontal_strip hc hs he hwidth hsmall (show i + 1 ≤ n by omega)
    (by simpa using hx₀) (by push_cast; linarith)
    (le_refl ((n : ℝ) - ((i + 1 : ℕ) : ℝ))) (by linarith)
  have hbottom : stairV n (i + 1) c s - 1 / 2 ≤ c * y - s * x := by
    have h := (abs_le.mp hright.2).1
    push_cast at h
    exact le_trans (by linarith) (sub_le_sub_right (mul_le_mul_of_nonneg_left hy₀ hc) _)
  have htop : c * y - s * x ≤ stairV n i c s + 1 / 2 := by
    exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hy₁ hc) _) (by
      have h := (abs_le.mp hleft.2).2
      linarith)
  have hstep : stairV n (i + 1) c s + 1 / 2 = stairV n i c s - 1 / 2 := by
    simp only [stairV, Nat.cast_add, Nat.cast_one]
    ring
  by_cases hu : stairV n i c s - 1 / 2 ≤ c * y - s * x
  · left
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · dsimp [stairU]
      have hx := mul_le_mul_of_nonneg_left hx₀ hc
      have hy := mul_le_mul_of_nonneg_left hy₀ hs
      nlinarith only [hx, hy, hwidth, mul_nonneg (add_nonneg hc hs) he, hslope]
    · have h := (abs_le.mp hleft.1).2
      have hy := mul_le_mul_of_nonneg_left hy₁ hs
      linarith
  · right
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, ?_⟩⟩
    · have h := (abs_le.mp hright.1).1
      push_cast at h
      have hy := mul_le_mul_of_nonneg_left hy₀ hs
      linarith
    · simp only [stairU, Nat.cast_add, Nat.cast_one]
      have hx := mul_le_mul_of_nonneg_left hx₁ hc
      have hy := mul_le_mul_of_nonneg_left hy₁ hs
      nlinarith only [hx, hy, hwidth, hslope, hc, mul_nonneg (add_nonneg hc hs) he]
    · linarith

private theorem small_rotation (n : ℕ) :
    ∃ c s e : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ 0 < e ∧ e < 1 ∧ c ^ 2 + s ^ 2 = 1 ∧
      2 * (c + s) * e ≤ 1 - c ∧
      (n : ℝ) * |1 - c - s| + s + (c + s) * e ≤ 1 / 2 ∧ s ≤ c / 2 := by
  let t : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  have htprod : t * (100 * ((n : ℝ) + 1)) = 1 := by
    dsimp [t]
    field_simp
  have htmax : t ≤ 1 / 100 := by nlinarith [mul_nonneg ht.le hn]
  let d := 1 + t ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  let c := (1 - t ^ 2) / d
  let s := (2 * t) / d
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - t by linarith)]
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hd.le
  have hc1 : c < 1 := (div_lt_iff₀ hd).mpr (by dsimp [d]; nlinarith)
  have hcLow : 1 - 2 * t ≤ c := (le_div_iff₀ hd).mpr (by
    dsimp [d]
    nlinarith [mul_nonneg (sq_nonneg t) ht.le])
  have hs0 : 0 ≤ s := div_nonneg (by positivity) hd.le
  have hsmax : s ≤ 2 * t := (div_le_iff₀ hd).mpr (by
    dsimp [d]
    nlinarith [mul_nonneg (sq_nonneg t) ht.le])
  let e := (1 - c) / 4
  have he : 0 < e := by dsimp [e]; linarith
  have hemax : e ≤ t / 2 := by dsimp [e]; linarith
  refine ⟨c, s, e, hc0, hs0, by exact he, by linarith, ?_, ?_, ?_, by linarith⟩
  · dsimp [c, s]
    field_simp
    ring
  · have h := mul_le_mul_of_nonneg_right (show 2 * (c + s) ≤ 4 by linarith) he.le
    dsimp [e] at h ⊢
    linarith
  · have hab : |1 - c - s| ≤ 2 * t := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ := mul_le_mul_of_nonneg_left hab hn
    have h₂ := mul_le_mul_of_nonneg_right (show c + s ≤ 2 by linarith) he.le
    nlinarith only [h₁, h₂, htprod, htmax, ht, hemax, hsmax]


private theorem index_in_unit_interval {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) :
    ∃ i : Fin n, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  by_cases hx : x < n
  · have hi : ⌊x⌋₊ < n := Nat.floor_lt (by positivity) |>.mpr hx
    exact ⟨⟨⌊x⌋₊, hi⟩, Nat.floor_le hx₀, (Nat.lt_floor_add_one x).le⟩
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have he : (n - 1 : ℕ) + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast he
    constructor <;> dsimp <;> linarith

private def LowerCell (n : ℕ) (x y : ℝ) : Prop :=
  ∃ i j : Fin n, i.val + j.val < n ∧
    (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 ∧
    (j.val : ℝ) ≤ y ∧ y ≤ (j.val : ℝ) + 1

private def UpperCell (n : ℕ) (x y : ℝ) : Prop :=
  ∃ i j : Fin n, n ≤ i.val + j.val ∧
    (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 ∧
    (j.val : ℝ) ≤ y ∧ y ≤ (j.val : ℝ) + 1

private theorem lower_column {n i : ℕ} {x y : ℝ} (hi : i < n)
    (hx : (i : ℝ) ≤ x) (hx' : x ≤ i + 1) (hy : 0 ≤ y) (hy' : y ≤ (n : ℝ) - i) :
    LowerCell n x y := by
  have hni : ((n - i : ℕ) : ℝ) = n - i := Nat.cast_sub hi.le
  obtain ⟨j, hj, hj'⟩ := index_in_unit_interval (n := n - i) (by omega) hy (by rwa [hni])
  have hjn := j.isLt
  exact ⟨⟨i, hi⟩, ⟨j.val, by omega⟩, by change i + j.val < n; omega, hx, hx', hj, hj'⟩

private theorem upper_column {n i : ℕ} {x y : ℝ} (hi₀ : 0 < i) (hi : i < n)
    (hx : (i : ℝ) ≤ x) (hx' : x ≤ i + 1) (hy : (n : ℝ) - i ≤ y) (hy' : y ≤ n) :
    UpperCell n x y := by
  have he : ((n - i : ℕ) : ℝ) = n - i := Nat.cast_sub hi.le
  obtain ⟨j, hj, hj'⟩ := index_in_unit_interval hi₀
    (show 0 ≤ y - ((n - i : ℕ) : ℝ) by linarith)
    (show y - ((n - i : ℕ) : ℝ) ≤ i by linarith)
  have hj'₀ := j.isLt
  refine ⟨⟨i, hi⟩, ⟨j.val + (n - i), by omega⟩, by change n ≤ i + (j.val + (n - i)); omega, hx, hx', ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

private theorem staircase_partition {n : ℕ} {e x y : ℝ} (hn : 0 < n)
    (he : 0 ≤ e) (he' : e < 1) (hx : 0 ≤ x) (hx' : x ≤ (n : ℝ) + e)
    (hy : 0 ≤ y) (hy' : y ≤ (n : ℝ) + e) :
    LowerCell n x y ∨ UpperCell n (x - e) (y - e) ∨
      (∃ i : ℕ, i < n ∧ (i : ℝ) ≤ x ∧ x ≤ i + 1 + e ∧
        (n : ℝ) - i ≤ y ∧ y ≤ n - i + e) ∨
      (∃ i : ℕ, i < n ∧ (i : ℝ) + 1 ≤ x ∧ x ≤ i + 1 + e ∧
        (n : ℝ) - (i + 1) ≤ y ∧ y ≤ n - i + e) := by
  by_cases hxN : x < n
  · let i := ⌊x⌋₊
    have hi : i < n := (Nat.floor_lt (by positivity)).mpr hxN
    have hix : (i : ℝ) ≤ x := Nat.floor_le hx
    have hix' : x ≤ (i : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    by_cases hlow : y ≤ (n : ℝ) - i
    · exact Or.inl (lower_column hi hix hix' hy hlow)
    rcases Nat.eq_zero_or_pos i with hi₀ | hi₀
    · right; right; left
      refine ⟨i, hi, hix, by linarith, by linarith, ?_⟩
      simpa [hi₀] using hy'
    · by_cases hwide : (i : ℝ) + e ≤ x
      · by_cases hu : (n : ℝ) - i + e ≤ y
        · exact Or.inr (Or.inl (upper_column hi₀ hi (by linarith) (by linarith)
            (by linarith) (by linarith)))
        · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hix, by linarith, by linarith, by linarith⟩))
      · let j := i - 1
        have hj : j + 1 = i := by dsimp [j]; omega
        have hj' : (j : ℝ) + 1 = i := by exact_mod_cast hj
        by_cases hu : (n : ℝ) - j + e ≤ y
        · by_cases hj₀ : 0 < j
          · exact Or.inr (Or.inl (upper_column hj₀ (show j < n by omega)
              (by linarith) (by linarith) (by linarith) (by linarith)))
          · right; right; right
            refine ⟨j, by omega, by linarith, by linarith, by linarith, ?_⟩
            have hzero : j = 0 := by omega
            simpa [hzero] using hy'
        · exact Or.inr (Or.inr (Or.inr
            ⟨j, by omega, by linarith, by linarith, by linarith, by linarith⟩))
  · let j := n - 1
    have hj : j + 1 = n := by dsimp [j]; omega
    have hj' : (j : ℝ) + 1 = n := by exact_mod_cast hj
    by_cases hu : (n : ℝ) - j + e ≤ y
    · by_cases hj₀ : 0 < j
      · exact Or.inr (Or.inl (upper_column hj₀ (show j < n by omega)
          (by linarith) (by linarith) (by linarith) (by linarith)))
      · right; right; right
        refine ⟨j, by omega, by linarith, by linarith, by linarith, ?_⟩
        have hzero : j = 0 := by omega
        simpa [hzero] using hy'
    · exact Or.inr (Or.inr (Or.inr
        ⟨j, by omega, by linarith, by linarith, by linarith, by linarith⟩))

private theorem axis_square {a b x y : ℝ} (hx : a ≤ x) (hx' : x ≤ a + 1)
    (hy : b ≤ y) (hy' : y ≤ b + 1) :
    insideUnit37327 (a + 1 / 2) (b + 1 / 2) 1 0 x y := by
  simp only [insideUnit37327, one_mul, zero_mul, add_zero, sub_zero]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private noncomputable def coverTile (n : ℕ) (c s e : ℝ) :
    (Fin n × Fin n) ⊕ Fin (n + 1) → (ℝ × ℝ) × (ℝ × ℝ)
  | .inl (i, j) =>
    let shift := if i.val + j.val < n then 0 else e
    (((i.val : ℝ) + shift + 1 / 2, (j.val : ℝ) + shift + 1 / 2), (1, 0))
  | .inr i =>
    let u := stairU n i.val c s
    let v := stairV n i.val c s
    ((c * u - s * v, s * u + c * v), (c, s))

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨c, s, e, hc, hs, he, he', hangle, hwidth, hsmall, hslope⟩ := small_rotation n
  let Tile := (Fin n × Fin n) ⊕ Fin (n + 1)
  let m := n ^ 2 + n + 1
  have hm : Fintype.card Tile = m := by
    simp [Tile, m, pow_two, add_assoc]
  let label : Tile ≃ Fin m := Fintype.equivFinOfCardEq hm
  let tile := coverTile n c s e
  refine ⟨(n : ℝ) + e, by linarith,
    fun i => (tile (label.symm i)).1.1,
    fun i => (tile (label.symm i)).1.2,
    fun i => (tile (label.symm i)).2.1,
    fun i => (tile (label.symm i)).2.2, ?_, ?_⟩
  · intro k
    change (tile (label.symm k)).2.1 ^ 2 + (tile (label.symm k)).2.2 ^ 2 = 1
    cases label.symm k with
    | inl ij => rcases ij with ⟨i, j⟩; norm_num [tile, coverTile]
    | inr i => exact hangle
  · intro x y hx hx' hy hy'
    have rotated (i : Fin (n + 1))
        (hu : |c * x + s * y - stairU n i.val c s| ≤ 1 / 2)
        (hv : |c * y - s * x - stairV n i.val c s| ≤ 1 / 2) :
        ∃ k : Fin m, insideUnit37327 (tile (label.symm k)).1.1
          (tile (label.symm k)).1.2 (tile (label.symm k)).2.1 (tile (label.symm k)).2.2 x y := by
      refine ⟨label (.inr i), ?_⟩
      rw [label.symm_apply_apply]
      exact inside_rotated_rectangle hangle hu hv
    rcases staircase_partition hn he.le he' hx hx' hy hy' with h | h | h | h
    · obtain ⟨i, j, hij, hxi, hxi', hyj, hyj'⟩ := h
      refine ⟨label (.inl (i, j)), ?_⟩
      dsimp only
      rw [label.symm_apply_apply]
      simpa [tile, coverTile, hij] using axis_square hxi hxi' hyj hyj'
    · obtain ⟨i, j, hij, hxi, hxi', hyj, hyj'⟩ := h
      refine ⟨label (.inl (i, j)), ?_⟩
      dsimp only
      rw [label.symm_apply_apply]
      have hi : ¬ i.val + j.val < n := not_lt.mpr hij
      simp only [tile, coverTile, hi, ite_false]
      exact axis_square (by linarith) (by linarith) (by linarith) (by linarith)
    · obtain ⟨i, hi, hx₀, hx₁, hy₀, hy₁⟩ := h
      obtain ⟨hu, hv⟩ := horizontal_strip hc hs he.le hwidth hsmall hi.le hx₀ hx₁ hy₀ hy₁
      exact rotated ⟨i, by omega⟩ hu hv
    · obtain ⟨i, hi, hx₀, hx₁, hy₀, hy₁⟩ := h
      rcases vertical_strip hc hs he.le hwidth hsmall hslope hi hx₀ hx₁ hy₀ hy₁
        with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact rotated ⟨i, by omega⟩ hu hv
      · exact rotated ⟨i + 1, by omega⟩ hu hv
