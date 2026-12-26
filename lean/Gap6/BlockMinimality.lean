import Gap6.BlockEnvelope
import Gap6.BlockArithmetic

namespace Gap6.Chunked

open Gap6

/-! Generic block minimality: the exact event list, one-based
envelope and H endpoint facts imply strict negative discrepancy at each
actual Pair event when the single integer leaf inequality is negative. -/

theorem analytic_block_event_count_lt_H
    {node : BlockNode} {events before after : List ℕ}
    {p N j L M : ℕ} {E : ℤ}
    (ha : 2 ≤ node.lo)
    (hp : node.lo ≤ p) (hhi : p < node.hi)
    (hevents : LeafEventsFor node events)
    (hprefix : pairCountLT 6 node.lo = N)
    (hrank : events = before ++ p :: after)
    (hj : before.length + 1 = j)
    (hmaximum : ExactListMaximum (oneBasedEnvelopeValues M node.lo events)
      (some E))
    (hL : (L : ℝ) / envelopeScale ≤ H (node.lo : ℝ))
    (hM : (M : ℝ) / envelopeScale ≤ hSlope (node.hi : ℝ))
    (hneg : (envelopeScale : ℤ) * (N : ℤ) - (L : ℤ) + E < 0) :
    (pairCount 6 p : ℝ) < H (p : ℝ) := by
  have hQ : (0 : ℝ) < envelopeScale := by
    norm_num [envelopeScale]
  have hcountNat : pairCount 6 p = N + j :=
    eventOrdinal_pairCount hevents hp hhi hprefix hrank hj
  have hcountReal : (pairCount 6 p : ℝ) = (N : ℝ) + (j : ℝ) := by
    exact_mod_cast hcountNat
  have hpb : (p : ℝ) ≤ (node.hi : ℝ) := by
    exact_mod_cast hhi.le
  have hap : (node.lo : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp
  have haReal : (2 : ℝ) ≤ (node.lo : ℝ) := by
    exact_mod_cast ha
  have hscaled : (L : ℝ) + (M : ℝ) * ((p : ℝ) - (node.lo : ℝ)) ≤
      (envelopeScale : ℝ) * H (p : ℝ) :=
    H_scaled_block_lower haReal hap hpb hQ hL hM
  have hEInt : intEnvelope M node.lo j p ≤ E :=
    eventOrdinal_envelope_le_emax hrank hj hmaximum
  unfold intEnvelope at hEInt
  have hEReal : (envelopeScale : ℝ) * (j : ℝ) -
      (M : ℝ) * ((p : ℝ) - (node.lo : ℝ)) ≤ (E : ℝ) := by
    have hcast : (envelopeScale : ℝ) * (j : ℝ) -
        (M : ℝ) * ((p - node.lo : ℕ) : ℝ) ≤ (E : ℝ) := by
      exact_mod_cast hEInt
    simpa only [Nat.cast_sub hp] using hcast
  have hnegReal : (envelopeScale : ℝ) * (N : ℝ) - (L : ℝ) + (E : ℝ) < 0 := by
    exact_mod_cast hneg
  rw [hcountReal]
  exact envelope_sign_core hQ hscaled hEReal hnegReal

#print axioms analytic_block_event_count_lt_H

end Gap6.Chunked
