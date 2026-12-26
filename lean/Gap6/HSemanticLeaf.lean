import Gap6.Chunked.R2LeafLemmas
import Gap6.HCalculus

namespace Gap6.HSemanticBridge

open Gap6
open Gap6.Chunked

/-- The analytic estimates attached to an existing prefix row. -/
def AnalyticHBounds (row : AnalyticLeafData) : Prop :=
  (row.L : ℝ) / envelopeScale ≤ H (row.lo : ℝ) ∧
    (row.M : ℝ) / envelopeScale ≤ hSlope (row.hi : ℝ)

/-- Ordinary per-leaf interpretation of H checks against the
GlobalLeafFact. This module does not import the global 21-chunk ownership
theorem, so its analytic/direct case proof remains independently recoverable. -/
theorem leaf_H_semantic {data : ChunkData} {offset k p : ℕ}
    {row : PrefixLeafResult}
    (hglobal : GlobalLeafFact data offset k row)
    (hinterval : data.leaves[k]!.lo ≤ p ∧ p < data.leaves[k]!.hi)
    (hAnalytic : ∀ a : ℕ,
      data.leaves[k]!.mode = some LeafMode.analytic →
      a < data.analytic.size →
      AnalyticRowSpec data.leaves[k]! data.analytic[a]! →
      AnalyticHBounds data.analytic[a]!)
    (hDirect : ∀ q : ℕ,
      data.leaves[k]!.mode = some (LeafMode.direct q) →
      q = p →
      row.eventCount = 1 ∧
        ((offset + row.prefixBefore + 1 : ℕ) : ℝ) < H (q : ℝ)) :
    ((∃ a : ℕ, data.leaves[k]!.mode = some LeafMode.analytic ∧
        AnalyticRowSpec data.leaves[k]! data.analytic[a]! ∧
        AnalyticHBounds data.analytic[a]!) ∨
      ∃ q : ℕ, data.leaves[k]!.mode = some (LeafMode.direct q) ∧
        q = p ∧ row.eventCount = 1 ∧ Pair 6 p ∧
        (pairCount 6 p : ℝ) < H (p : ℝ)) := by
  let leaf := data.leaves[k]!
  have hmodeSpec : LeafModeSpec leaf := by
    have hglobalCopy := hglobal
    rcases hglobalCopy with ⟨_, _, _, hmode, _, _, _⟩
    exact hmode
  cases hmode : leaf.mode with
  | none =>
      simp [LeafModeSpec, hmode] at hmodeSpec
  | some mode =>
      cases mode with
      | analytic =>
          have hanalyticMode : leaf.mode = some LeafMode.analytic := hmode
          obtain ⟨a, _, ha, hrowSpec, _, _, _, _⟩ :=
            globalLeafFact_analytic hglobal hanalyticMode
          exact Or.inl ⟨a, rfl, hrowSpec,
            hAnalytic a hanalyticMode ha hrowSpec⟩
      | direct q =>
          have hdirectMode : leaf.mode = some (LeafMode.direct q) := hmode
          have hleafShape : leaf.hi = leaf.lo + 1 ∧ q = leaf.lo := by
            simpa [LeafModeSpec, hdirectMode] using hmodeSpec
          have hqeq : q = p := by
            have hqlo : q = data.leaves[k]!.lo := by
              simpa only [leaf] using hleafShape.2
            have hshape : data.leaves[k]!.hi = data.leaves[k]!.lo + 1 := by
              simpa only [leaf] using hleafShape.1
            rcases hinterval with ⟨hlo, hhi⟩
            omega
          obtain ⟨hevent, hsign⟩ := hDirect q hdirectMode hqeq
          have hpair : Pair 6 q :=
            (globalLeafFact_direct hglobal hdirectMode).1.mp hevent
          have hglobalCopy := hglobal
          rcases hglobalCopy with ⟨_, _, _, _, _, hresult, _⟩
          have hrowHi : row.hi = leaf.hi :=
            (leafResultSemantic_shape hresult).2.1
          have hcount := (globalLeafFact_count hglobal).2
          have hcountNat : pairCount 6 q = offset + row.prefixBefore + 1 := by
            rw [pairCount_eq_countLT_succ]
            simpa [hrowHi, hleafShape.1, hleafShape.2, hevent] using hcount
          have hcountCast : (pairCount 6 q : ℝ) =
              ((offset + row.prefixBefore + 1 : ℕ) : ℝ) :=
            congrArg (fun n : ℕ => (n : ℝ)) hcountNat
          have hnegative : (pairCount 6 q : ℝ) < H (q : ℝ) := by
            rw [hcountCast]
            exact hsign
          exact Or.inr ⟨q, rfl, hqeq, hevent,
            by simpa [hqeq] using hpair,
            by simpa [hqeq] using hnegative⟩

#print axioms leaf_H_semantic

end Gap6.HSemanticBridge
