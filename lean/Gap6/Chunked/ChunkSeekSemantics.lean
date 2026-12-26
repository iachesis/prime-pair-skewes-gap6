import Gap6.SieveCorrectness
import Gap6.Chunked.ChunkRuntime

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Generic cursor seeking for an independently initialized chunk.

    The map/size and cursor-field lemmas are proved before the concrete
    `initialStrikeState` is mentioned.  The concrete 2.3M-cursor value is
    therefore never simplified or evaluated during proof elaboration. -/

theorem seekCursorAt_valid {lo : ℕ} {cursor : StrikeCursor}
    (hcursor : CursorValid prefixLower cursor) :
    CursorValid lo (seekCursorAt lo cursor) := by
  rcases hcursor with ⟨hq, h7, hr, hq2, hnext, hprog, hleast⟩
  let period := wheelModulus * cursor.q
  let lower := max (cursor.q * cursor.q) lo
  have hperiod : 0 < period := by
    dsimp [period]
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  have hge := firstAtLeast_ge cursor.next period lower hperiod
  have hsub := firstAtLeast_sub_dvd cursor.next period lower hperiod
  have hnewprog :
      cursorProgression cursor.q cursor.residue
        (firstAtLeast cursor.next period lower) := by
    rcases hsub.2 with ⟨k, hk⟩
    have hstart : cursor.next ≤ firstAtLeast cursor.next period lower := hsub.1
    have hsum :
        firstAtLeast cursor.next period lower = cursor.next + period * k := by
      calc
        firstAtLeast cursor.next period lower =
            firstAtLeast cursor.next period lower - cursor.next + cursor.next :=
          (Nat.sub_add_cancel hstart).symm
        _ = k * period + cursor.next := by
          rw [hk]
          simp [Nat.mul_comm]
        _ = cursor.next + period * k := by
          simp [Nat.add_comm, Nat.mul_comm]
    rw [hsum]
    simpa [period, Nat.mul_comm] using
      (cursorProgression_iter (q := cursor.q) (r := cursor.residue)
        (n := cursor.next) (k := k) hprog)
  have hnewleast :
      ∀ n, cursorProgression cursor.q cursor.residue n →
        max (cursor.q * cursor.q) lo ≤ n →
          firstAtLeast cursor.next period lower ≤ n := by
    intro n hn hnlow
    have hnq2 : cursor.q * cursor.q ≤ n :=
      le_trans (le_max_left _ _) hnlow
    have hq8 : 8 ≤ cursor.q := by omega
    have hq2 : 2 ≤ cursor.q := by omega
    have hsq : 2 * 2 ≤ cursor.q * cursor.q := Nat.mul_le_mul hq2 hq2
    have hnlarge : 2 ≤ n := by
      have hsq' : 4 ≤ cursor.q * cursor.q := by norm_num at hsq ⊢; exact hsq
      omega
    have hnbase : prefixLower ≤ n := by
      norm_num [prefixLower]
      omega
    have hnextn := hleast n hn (max_le hnq2 hnbase)
    have hperdvd := period_dvd_sub_of_progressions hq h7 hprog hn hnextn
    exact firstAtLeast_le_of_multiple hnextn hnlow hperiod hperdvd
  have hnewhi : lo ≤ firstAtLeast cursor.next period lower := by
    exact le_trans (le_max_right _ _) hge
  have hnewq2 : cursor.q * cursor.q ≤ firstAtLeast cursor.next period lower := by
    exact le_trans (le_max_left _ _) hge
  refine ⟨hq, h7, hr, hnewq2, hnewhi, hnewprog, hnewleast⟩

theorem seekCursorAt_wheel_valid {lo : ℕ} {cursor : StrikeCursor}
    (hcursor : WheelCursorValid prefixLower cursor) :
    WheelCursorValid lo (seekCursorAt lo cursor) :=
  ⟨seekCursorAt_valid hcursor.1, by simpa [seekCursorAt] using hcursor.2⟩

theorem seekStrikeStateAt_size (lo : ℕ) (state : StrikeState) :
    (seekStrikeStateAt lo state).cursors.size = state.cursors.size := by
  simp [seekStrikeStateAt]

theorem seekStrikeStateAt_cursor_eq (lo : ℕ) (state : StrikeState) (i : ℕ)
    (hi : i < state.cursors.size) :
    (seekStrikeStateAt lo state).cursors[i]! = seekCursorAt lo state.cursors[i]! := by
  simp [seekStrikeStateAt, hi]

theorem seekStrikeStateAt_all_wheel_valid {lo : ℕ} {state : StrikeState}
    (hstate : AllWheelCursorValid prefixLower state.cursors) :
    AllWheelCursorValid lo (seekStrikeStateAt lo state).cursors := by
  intro i hi
  have hi0 : i < state.cursors.size := by
    rw [← seekStrikeStateAt_size lo state]
    exact hi
  rw [seekStrikeStateAt_cursor_eq lo state i hi0]
  exact seekCursorAt_wheel_valid (hstate i hi0)

theorem seekStrikeStateAt_cursor_family (required : List ℕ) {lo : ℕ}
    {state : StrikeState}
    (hstate : CursorFamilyFor required state.cursors) :
    CursorFamilyFor required (seekStrikeStateAt lo state).cursors := by
  intro q r hreq hq h7 hr hrank
  obtain ⟨i, hi, hqi, hri⟩ := hstate q r hreq hq h7 hr hrank
  have hi0 : i < state.cursors.size := hi
  have himap : i < (seekStrikeStateAt lo state).cursors.size := by
    rw [seekStrikeStateAt_size]
    exact hi
  refine ⟨i, himap, ?_, ?_⟩
  · rw [seekStrikeStateAt_cursor_eq lo state i hi0]
    simpa [seekCursorAt] using hqi
  · rw [seekStrikeStateAt_cursor_eq lo state i hi0]
    simpa [seekCursorAt] using hri

theorem initialChunk_all_wheel_valid (lo : ℕ) :
    AllWheelCursorValid lo (initialChunkStrikeState lo).cursors := by
  change AllWheelCursorValid lo
    (seekStrikeStateAt lo (initialStrikeState ())).cursors
  exact seekStrikeStateAt_all_wheel_valid
    (state := initialStrikeState ()) initial_all_wheel_valid

theorem initialChunk_cursor_family (lo : ℕ) :
    CursorFamilyFor (executableBasePrimesBelow basePrimeLimit)
      (initialChunkStrikeState lo).cursors := by
  change CursorFamilyFor (executableBasePrimesBelow basePrimeLimit)
    (seekStrikeStateAt lo (initialStrikeState ())).cursors
  exact seekStrikeStateAt_cursor_family
    (state := initialStrikeState ())
    (executableBasePrimesBelow basePrimeLimit) initial_all_cursor_family

end Gap6.Chunked
