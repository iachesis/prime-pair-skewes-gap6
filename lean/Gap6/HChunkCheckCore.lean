import Gap6.HCheckCore
import Gap6.Execution.ChunkData

namespace Gap6.Chunked

open Gap6

/-- Executable H checks for a slice of the existing analytic array.  The slice
uses indices into `data.analytic`; it introduces no leaf partition or copied
certificate rows. -/
def analyticHCheckSlice (data : ChunkData) (lo hi : ℕ) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ data.analytic.size ∧
    ∀ k ∈ Finset.Ico lo hi, analyticHCheck data.analytic[k]! = true)

theorem analyticHCheckSlice_row_check {data : ChunkData} {lo hi k : ℕ}
    (hcheck : analyticHCheckSlice data lo hi = true)
    (hlo : lo ≤ k) (hhi : k < hi) :
    analyticHCheck data.analytic[k]! = true := by
  have h := of_decide_eq_true (by simpa only [analyticHCheckSlice] using hcheck)
  exact h.2.2 k (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)

/-- Any analytic row covered by a successful slice check has the ordinary H
and slope conclusions of `analyticHCheck_sound`. -/
theorem analyticHCheckSlice_sound {data : ChunkData} {lo hi k : ℕ}
    (hc : hCoefficientDyadic.Sound (C 6))
    (hcheck : analyticHCheckSlice data lo hi = true)
    (hlo : lo ≤ k) (hhi : k < hi) :
    ((data.analytic[k]!.L : ℝ) / envelopeScale ≤
        H (data.analytic[k]!.lo : ℝ)) ∧
      ((data.analytic[k]!.M : ℝ) / envelopeScale ≤
        hSlope (data.analytic[k]!.hi : ℝ)) := by
  exact analyticHCheck_sound hc (analyticHCheckSlice_row_check hcheck hlo hhi)

/-- One canonical leaf-indexed direct-prior check.  Analytic leaves are
vacuous. A direct leaf below `priorHi` must match its existing expected row as
a singleton event, and its global inclusive count is checked against H. The
candidate at `priorHi` is deliberately left to the separate candidate gate. -/
def directPriorHCheckAt (data : ChunkData) (offset k : ℕ) : Bool :=
  if hk : k < data.leaves.size then
    if he : k < data.expected.size then
      match data.leaves[k]!.mode with
      | some (LeafMode.direct p) =>
          if hprior : p < data.priorHi then
            decide (data.expected[k].eventCount = 1 ∧
              data.expected[k].firstEvent = some p ∧
              data.expected[k].lastEvent = some p ∧
              directHCheck p (offset + data.expected[k].prefixBefore + 1) = true)
          else true
      | _ => true
    else false
  else false

/-- Executable direct-prior checks over a slice of the existing leaf and
expected-result arrays. -/
def directPriorHCheckSlice (data : ChunkData) (offset lo hi : ℕ) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ data.leaves.size ∧ hi ≤ data.expected.size ∧
    ∀ k ∈ Finset.Ico lo hi, directPriorHCheckAt data offset k = true)

theorem directPriorHCheckSlice_row_check {data : ChunkData} {offset lo hi k : ℕ}
    (hcheck : directPriorHCheckSlice data offset lo hi = true)
    (hlo : lo ≤ k) (hhi : k < hi) :
    directPriorHCheckAt data offset k = true := by
  have h := of_decide_eq_true (by simpa only [directPriorHCheckSlice] using hcheck)
  exact h.2.2.2 k (Finset.mem_Ico.mpr ⟨hlo, hhi⟩)

/-- A successful slice check proves the exact singleton expected-row fields
and the strict negative sign for each covered direct prior leaf. -/
theorem directPriorHCheckAt_sound {data : ChunkData} {offset k p : ℕ}
    (hc : hCoefficientDyadic.Sound (C 6))
    (hcheck : directPriorHCheckAt data offset k = true)
    (hk : k < data.leaves.size) (he : k < data.expected.size)
    (hmode : data.leaves[k]!.mode = some (LeafMode.direct p))
    (hprior : p < data.priorHi) :
    (data.expected[k]).eventCount = 1 ∧
      (data.expected[k]).firstEvent = some p ∧
      (data.expected[k]).lastEvent = some p ∧
      ((offset + (data.expected[k]).prefixBefore + 1 : ℕ) : ℝ) < H (p : ℝ) := by
  have hcheck' := hcheck
  simp only [directPriorHCheckAt, dif_pos hk, dif_pos he, hmode] at hcheck'
  simp only [dif_pos hprior] at hcheck'
  have hfields := of_decide_eq_true hcheck'
  rcases hfields with ⟨hevent, hfirst, hlast, hnumeric⟩
  have hsign := directHCheck_sound hc hnumeric
  exact ⟨hevent, hfirst, hlast, hsign⟩

/-- A successful direct-prior slice check yields the ordinary sign at every
covered direct prior leaf, using the corresponding canonical expected row. -/
theorem directPriorHCheckSlice_sound {data : ChunkData} {offset lo hi k p : ℕ}
    (hc : hCoefficientDyadic.Sound (C 6))
    (hcheck : directPriorHCheckSlice data offset lo hi = true)
    (hlo : lo ≤ k) (hhi : k < hi)
    (hk : k < data.leaves.size) (he : k < data.expected.size)
    (hmode : data.leaves[k]!.mode = some (LeafMode.direct p))
    (hprior : p < data.priorHi) :
    (data.expected[k]).eventCount = 1 ∧
      (data.expected[k]).firstEvent = some p ∧
      (data.expected[k]).lastEvent = some p ∧
      ((offset + (data.expected[k]).prefixBefore + 1 : ℕ) : ℝ) < H (p : ℝ) := by
  exact directPriorHCheckAt_sound hc
    (directPriorHCheckSlice_row_check hcheck hlo hhi) hk he hmode hprior

end Gap6.Chunked

#print axioms Gap6.Chunked.analyticHCheckSlice_row_check
#print axioms Gap6.Chunked.analyticHCheckSlice_sound
#print axioms Gap6.Chunked.directPriorHCheckSlice_row_check
#print axioms Gap6.Chunked.directPriorHCheckAt_sound
#print axioms Gap6.Chunked.directPriorHCheckSlice_sound
