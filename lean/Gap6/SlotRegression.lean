import Gap6.PairSieve

namespace Gap6

/-! Small semantic/index checks for the half-open wheel-slot boundary.

    These checks intentionally use a direct bounded count of represented
    naturals.  They are a regression harness for the production index
    arithmetic, not a second sieve or a generic indexing abstraction. -/

def representedCountInRange (lo hi : ℕ) : ℕ :=
  (List.range (hi - lo)).foldl
    (fun count offset => if represented (lo + offset) then count + 1 else count) 0

def representedLocalIndicesOK (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun offset =>
    let n := lo + offset
    if represented n then decide (localSlot lo n < slotCount lo hi) else true)

def representedBoundaryIndicesOK (lo hi : ℕ) : Bool :=
  let count := representedCountInRange lo hi
  if count = 0 then true
  else
    let first := firstWheelAtOrAfter (max lo 8)
    let last := lastWheelBefore hi
    decide (lo ≤ first ∧ first < hi ∧ represented first) &&
      decide (lo ≤ last ∧ last < hi ∧ represented last) &&
      decide (localSlot lo first = 0) &&
      decide (localSlot lo last + 1 = slotCount lo hi)

def slotIndexRangeOK (lo hi : ℕ) : Bool :=
  (slotCount lo hi == representedCountInRange lo hi) &&
    representedLocalIndicesOK lo hi &&
    representedBoundaryIndicesOK lo hi

def slotRegressionWidths (lo width : ℕ) : Bool :=
  if h : width < 65 then
    slotIndexRangeOK lo (lo + width) &&
      slotRegressionWidths lo (width + 1)
  else true
termination_by 65 - width
decreasing_by omega

def slotRegressionStarts (lo : ℕ) : Bool :=
  if h : lo < 420 then
    slotRegressionWidths lo 0 && slotRegressionStarts (lo + 1)
  else true
termination_by 420 - lo
decreasing_by omega

def slotRegressionFailures : List (ℕ × ℕ) :=
  (List.range 420).flatMap (fun lo =>
    (List.range 65).filterMap (fun width =>
      if slotIndexRangeOK lo (lo + width) then none else some (lo, width)))

theorem slotCount_empty_range (h : hi ≤ lo) : slotCount lo hi = 0 := by
  simp [slotCount, h]

theorem slotCount_uses_global_coordinates
    (hlohi : lo < hi)
    (hfirst : firstWheelAtOrAfter (max lo 8) ≤ lastWheelBefore hi) :
    slotCount lo hi =
      globalSlot (lastWheelBefore hi) + 1 -
        globalSlot (firstWheelAtOrAfter (max lo 8)) := by
  simp [slotCount, hlohi, Nat.not_lt.mpr hfirst]

theorem localSlot_firstWheel :
    localSlot lo (firstWheelAtOrAfter (max lo 8)) = 0 := by
  simp [localSlot, firstSlotAtOrAfter]

end Gap6
