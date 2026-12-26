import Gap6.C6FiniteProduct

namespace Gap6

/-- A closed nonnegative interval whose endpoints are numerators at `residualScale`. -/
structure PositiveDyadic where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr

/-- The real interval represented by a `PositiveDyadic`. -/
def PositiveDyadic.Sound (i : PositiveDyadic) (x : ℝ) : Prop :=
  (i.lo : ℝ) / residualScale ≤ x ∧ x ≤ (i.hi : ℝ) / residualScale

theorem residualScale_pos : 0 < residualScale := by
  unfold residualScale residualBits
  positivity

/-- The exact singleton interval for a natural number. -/
def positiveDyadicFromNat (n : ℕ) : PositiveDyadic :=
  ⟨n * residualScale, n * residualScale⟩

theorem positiveDyadicFromNat_sound (n : ℕ) :
    (positiveDyadicFromNat n).Sound n := by
  have hs : (residualScale : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast residualScale_pos)
  have hval : ((n * residualScale : ℕ) : ℝ) / residualScale = n := by
    rw [Nat.cast_mul]
    field_simp
  constructor
  · simpa [PositiveDyadic.Sound, positiveDyadicFromNat] using
      (le_of_eq hval : ((n * residualScale : ℕ) : ℝ) / residualScale ≤ n)
  · simpa [PositiveDyadic.Sound, positiveDyadicFromNat] using
      (le_of_eq hval.symm : n ≤ ((n * residualScale : ℕ) : ℝ) / residualScale)

/-- Outward-rounded addition. -/
def positiveDyadicAdd (a b : PositiveDyadic) : PositiveDyadic :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

theorem positiveDyadicAdd_sound {a b : PositiveDyadic} {x y : ℝ}
    (ha : a.Sound x) (hb : b.Sound y) :
    (positiveDyadicAdd a b).Sound (x + y) := by
  constructor
  · dsimp [PositiveDyadic.Sound, positiveDyadicAdd]
    rw [Nat.cast_add, add_div]
    exact add_le_add ha.1 hb.1
  · dsimp [PositiveDyadic.Sound, positiveDyadicAdd]
    rw [Nat.cast_add, add_div]
    exact add_le_add ha.2 hb.2

/-- Outward-rounded multiplication, using floor below and ceiling above. -/
def positiveDyadicMul (a b : PositiveDyadic) : PositiveDyadic :=
  ⟨(a.lo * b.lo) / residualScale,
    residualCeilDiv (a.hi * b.hi) residualScale⟩

theorem positiveDyadicMul_sound {a b : PositiveDyadic} {x y : ℝ}
    (ha : a.Sound x) (hb : b.Sound y) :
    (positiveDyadicMul a b).Sound (x * y) := by
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hsn : 0 < residualScale := residualScale_pos
  have hax : 0 ≤ x := le_trans (by positivity) ha.1
  have hay : 0 ≤ y := le_trans (by positivity) hb.1
  constructor
  · dsimp [PositiveDyadic.Sound, positiveDyadicMul]
    calc
      ((a.lo * b.lo / residualScale : ℕ) : ℝ) / residualScale ≤
          ((a.lo * b.lo : ℕ) : ℝ) / residualScale / residualScale := by
        exact div_le_div_of_nonneg_right
          (residualNatDivCastLe _ _ hsn) (by exact_mod_cast hs.le)
      _ = ((a.lo : ℝ) / residualScale) * ((b.lo : ℝ) / residualScale) := by
        push_cast
        field_simp
      _ ≤ x * y := mul_le_mul ha.1 hb.1 (by positivity) hax
  · dsimp [PositiveDyadic.Sound, positiveDyadicMul]
    calc
      x * y ≤ ((a.hi : ℝ) / residualScale) * ((b.hi : ℝ) / residualScale) :=
        mul_le_mul ha.2 hb.2 hay (by positivity)
      _ = ((a.hi * b.hi : ℕ) : ℝ) / residualScale / residualScale := by
        push_cast
        field_simp
      _ ≤ (residualCeilDiv (a.hi * b.hi) residualScale : ℝ) / residualScale := by
        exact div_le_div_of_nonneg_right
          (residualNatCastLeCeilDiv _ _ hsn) (by exact_mod_cast hs.le)

/-- Outward-rounded reciprocal. The positive lower endpoint is explicit. -/
def positiveDyadicInv (a : PositiveDyadic) : PositiveDyadic :=
  ⟨(residualScale * residualScale) / a.hi,
    residualCeilDiv (residualScale * residualScale) a.lo⟩

theorem positiveDyadicInv_sound {a : PositiveDyadic} {x : ℝ}
    (ha : a.Sound x) (hlo : 0 < a.lo) (hx : 0 < x) :
    (positiveDyadicInv a).Sound x⁻¹ := by
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hsn : 0 < residualScale := residualScale_pos
  have hloR : (0 : ℝ) < a.lo := by exact_mod_cast hlo
  have hupperpos : (0 : ℝ) < (a.hi : ℝ) / residualScale :=
    lt_of_lt_of_le hx ha.2
  have hhi : (0 : ℝ) < a.hi :=
    (div_pos_iff_of_pos_right hs).mp hupperpos
  have hhiN : 0 < a.hi := by exact_mod_cast hhi
  constructor
  · dsimp [PositiveDyadic.Sound, positiveDyadicInv]
    calc
      ((residualScale * residualScale / a.hi : ℕ) : ℝ) / residualScale ≤
          ((residualScale * residualScale : ℕ) : ℝ) / a.hi / residualScale := by
        exact div_le_div_of_nonneg_right
          (residualNatDivCastLe _ _ hhiN) (by exact_mod_cast hs.le)
      _ = (residualScale : ℝ) / a.hi := by
        push_cast
        field_simp
      _ = ((a.hi : ℝ) / residualScale)⁻¹ := by field_simp
      _ ≤ x⁻¹ := (inv_le_inv₀ hupperpos hx).2 ha.2
  · dsimp [PositiveDyadic.Sound, positiveDyadicInv]
    calc
      x⁻¹ ≤ ((a.lo : ℝ) / residualScale)⁻¹ :=
        (inv_le_inv₀ hx (div_pos hloR hs)).2 ha.1
      _ = (residualScale : ℝ) / a.lo := by field_simp
      _ = ((residualScale * residualScale : ℕ) : ℝ) / a.lo / residualScale := by
        push_cast
        field_simp
      _ ≤ (residualCeilDiv (residualScale * residualScale) a.lo : ℝ) /
            residualScale := by
        exact div_le_div_of_nonneg_right
          (residualNatCastLeCeilDiv _ _ hlo) (by exact_mod_cast hs.le)

/-- Outward-rounded division by an interval with positive lower endpoint. -/
def positiveDyadicDiv (a b : PositiveDyadic) : PositiveDyadic :=
  positiveDyadicMul a (positiveDyadicInv b)

theorem positiveDyadicDiv_sound {a b : PositiveDyadic} {x y : ℝ}
    (ha : a.Sound x) (hb : b.Sound y) (hlo : 0 < b.lo) (hy : 0 < y) :
    (positiveDyadicDiv a b).Sound (x / y) := by
  have hinv := positiveDyadicInv_sound hb hlo hy
  have hmul := positiveDyadicMul_sound ha hinv
  simpa [positiveDyadicDiv, div_eq_mul_inv] using hmul

/-- Outward-rounded subtraction for semantically ordered nonnegative values. -/
def positiveDyadicSub (a b : PositiveDyadic) : PositiveDyadic :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

theorem positiveDyadicSub_sound {a b : PositiveDyadic} {x y : ℝ}
    (ha : a.Sound x) (hb : b.Sound y) (hxy : y ≤ x) :
    (positiveDyadicSub a b).Sound (x - y) := by
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hupper : (b.lo : ℝ) / residualScale ≤ (a.hi : ℝ) / residualScale :=
    le_trans hb.1 (le_trans hxy ha.2)
  have hupperR : (b.lo : ℝ) ≤ (a.hi : ℝ) :=
    (div_le_div_iff_of_pos_right hs).mp hupper
  have hupperN : b.lo ≤ a.hi := by exact_mod_cast hupperR
  constructor
  · dsimp [PositiveDyadic.Sound, positiveDyadicSub]
    by_cases hcase : a.lo ≤ b.hi
    · simp [hcase]
      exact hxy
    · have hsub : b.hi ≤ a.lo := Nat.le_of_lt (Nat.lt_of_not_ge hcase)
      calc
        ((a.lo - b.hi : ℕ) : ℝ) / residualScale =
            (a.lo : ℝ) / residualScale - (b.hi : ℝ) / residualScale := by
          rw [Nat.cast_sub hsub, sub_div]
        _ ≤ x - y := sub_le_sub ha.1 hb.2
  · dsimp [PositiveDyadic.Sound, positiveDyadicSub]
    calc
      ((a.hi - b.lo : ℕ) : ℝ) / residualScale =
          (a.hi : ℝ) / residualScale - (b.lo : ℝ) / residualScale := by
        rw [Nat.cast_sub hupperN, sub_div]
      _ ≥ x - y := sub_le_sub ha.2 hb.1

end Gap6

#print axioms Gap6.positiveDyadicAdd_sound
#print axioms Gap6.positiveDyadicMul_sound
#print axioms Gap6.positiveDyadicInv_sound
#print axioms Gap6.positiveDyadicDiv_sound
#print axioms Gap6.positiveDyadicFromNat_sound
#print axioms Gap6.positiveDyadicSub_sound
