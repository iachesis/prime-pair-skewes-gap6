import Gap6.SieveCoreSemantics
import Gap6.CursorArithmetic

namespace Gap6

/-! The strike proof uses one strong cursor invariant.  It records the
    progression represented by a cursor and the fact that `next` is the
    least progression member at or beyond the square and segment lower
    bounds.  All facts in this file are ordinary kernel-checked proofs. -/

def cursorProgression (q r n : ℕ) : Prop :=
  q ∣ n ∧ n % wheelModulus = r % wheelModulus

theorem crtFirst_progression {q r : ℕ} (hq : Nat.Prime q) (h7 : 7 < q)
    (hr : r < wheelModulus) :
    cursorProgression q r (crtFirst q r) := by
  constructor
  · exact crtFirst_dvd hq h7 hr
  · exact crtFirst_residue hr

theorem crtFirst_le_of_progression {q r n : ℕ} (hq : Nat.Prime q) (h7 : 7 < q)
    (hr : r < wheelModulus) (hnq : q ∣ n)
    (hnr : n % wheelModulus = r % wheelModulus)
    (hnbase : q * q ≤ n) :
    crtFirst q r ≤ n := by
  by_contra h
  have hlt : n < crtFirst q r := by omega
  have hqsub : q ∣ crtFirst q r - n :=
    Nat.dvd_sub (crtFirst_dvd hq h7 hr) hnq
  have hmod : n ≡ crtFirst q r [MOD wheelModulus] := by
    rw [Nat.ModEq]
    calc
      n % wheelModulus = r % wheelModulus := hnr
      _ = crtFirst q r % wheelModulus := (crtFirst_residue hr).symm
  have hmod' : wheelModulus ∣ crtFirst q r - n := by
    exact (Nat.modEq_iff_dvd' (a := n) (b := crtFirst q r)
      (n := wheelModulus) (Nat.le_of_lt hlt)).mp hmod
  have hprod : wheelModulus * q ∣ crtFirst q r - n := by
    exact (prime_coprime_210 hq h7).mul_dvd_of_dvd_of_dvd hmod' hqsub
  have hsmall : crtFirst q r - n < wheelModulus * q := by
    have hcrt := crtFirst_lt hq hr
    omega
  rcases hprod with ⟨k, hk⟩
  have hpos : 0 < crtFirst q r - n := by omega
  have hp : 0 < wheelModulus * q := by
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  by_cases hk0 : k = 0
  · subst k
    simp at hk
    omega
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hmul : wheelModulus * q ≤ wheelModulus * q * k :=
      Nat.le_mul_of_pos_right _ hkpos
    have hdiff : wheelModulus * q ≤ crtFirst q r - n := by
      rw [hk]
      exact hmul
    omega

theorem ceil_mul_ge (x period : ℕ) (hp : 0 < period) :
    x ≤ (x + period - 1) / period * period := by
  have hdiv := Nat.mod_add_div (x + period - 1) period
  have hrem : (x + period - 1) % period < period := Nat.mod_lt _ hp
  have hdiv' : (x + period - 1) % period +
      ((x + period - 1) / period) * period = x + period - 1 := by
    simpa [Nat.mul_comm] using hdiv
  omega

theorem firstAtLeast_ge (start period lower : ℕ) (hp : 0 < period) :
    lower ≤ firstAtLeast start period lower := by
  unfold firstAtLeast
  split
  · omega
  · have hsl : start ≤ lower := by omega
    have hceil := ceil_mul_ge (lower - start) period hp
    have hsub : lower - start + start = lower := Nat.sub_add_cancel hsl
    omega

theorem firstAtLeast_sub_dvd (start period lower : ℕ) (hp : 0 < period) :
    start ≤ firstAtLeast start period lower ∧
    period ∣ firstAtLeast start period lower - start := by
  unfold firstAtLeast
  split
  · exact ⟨le_rfl, by simp⟩
  · constructor
    · omega
    · refine ⟨(lower - start + period - 1) / period, ?_⟩
      simp [Nat.mul_comm]

theorem firstAtLeast_eq_of_ge (start period lower : ℕ) (h : lower ≤ start) :
    firstAtLeast start period lower = start := by
  simp [firstAtLeast, h]

theorem strikeCount_ge (next hi period : ℕ) (hp : 0 < period) :
    hi ≤ next + strikeCount next hi period * period := by
  unfold strikeCount
  split
  · omega
  · have hdiv := Nat.mod_add_div (hi - 1 - next) period
    have hrem : (hi - 1 - next) % period < period := Nat.mod_lt _ hp
    have hsub : hi - 1 - next + next + 1 = hi := by omega
    have hdiv' : (hi - 1 - next) % period +
        ((hi - 1 - next) / period) * period = hi - 1 - next := by
      simpa [Nat.mul_comm] using hdiv
    have hrem' : (hi - 1 - next) % period + 1 ≤ period := by omega
    have hmul : ((hi - 1 - next) / period + 1) * period =
        ((hi - 1 - next) / period) * period + period := by
      simp [Nat.add_mul]
    omega

theorem strikeCount_below (next hi period : ℕ) {k : ℕ}
    (hp : 0 < period) (hk : k < strikeCount next hi period) :
    next + k * period < hi := by
  unfold strikeCount at hk
  split at hk
  · omega
  · have hdiv := Nat.mod_add_div (hi - 1 - next) period
    have hrem : (hi - 1 - next) % period < period := Nat.mod_lt _ hp
    have hsub : hi - 1 - next + next + 1 = hi := by omega
    have hdiv' : (hi - 1 - next) % period +
        ((hi - 1 - next) / period) * period = hi - 1 - next := by
      simpa [Nat.mul_comm] using hdiv
    have hle : k ≤ (hi - 1 - next) / period := by omega
    have hprod : k * period ≤
        ((hi - 1 - next) / period) * period :=
      Nat.mul_le_mul_right period hle
    omega

theorem strikeCount_le_of_multiple {next hi period n : ℕ}
    (hnext : next ≤ n) (hhi : hi ≤ n) (hp : 0 < period)
    (hdvd : period ∣ n - next) :
    next + strikeCount next hi period * period ≤ n := by
  rcases hdvd with ⟨k, hk⟩
  unfold strikeCount
  split
  · omega
  · have hdiv := Nat.mod_add_div (hi - 1 - next) period
    have hrem : (hi - 1 - next) % period < period := Nat.mod_lt _ hp
    have hsub : hi - 1 - next + next + 1 = hi := by omega
    have hdiv' : (hi - 1 - next) % period +
        ((hi - 1 - next) / period) * period = hi - 1 - next := by
      simpa [Nat.mul_comm] using hdiv
    have hk' : n - next = k * period := by simpa [Nat.mul_comm] using hk
    have hleq : (hi - 1 - next) / period < k := by
      by_contra hnot
      have hge : k ≤ (hi - 1 - next) / period := by omega
      have hprod : k * period ≤
          ((hi - 1 - next) / period) * period :=
        Nat.mul_le_mul_right period hge
      omega
    have hprod : ((hi - 1 - next) / period + 1) * period ≤ k * period := by
      have hsucc : (hi - 1 - next) / period + 1 ≤ k := by omega
      exact Nat.mul_le_mul_right period hsucc
    omega

def CursorValid (lo : ℕ) (cursor : StrikeCursor) : Prop :=
  Nat.Prime cursor.q ∧ 7 < cursor.q ∧ cursor.residue < wheelModulus ∧
    cursor.q * cursor.q ≤ cursor.next ∧ lo ≤ cursor.next ∧
    cursorProgression cursor.q cursor.residue cursor.next ∧
    ∀ n, cursorProgression cursor.q cursor.residue n →
      max (cursor.q * cursor.q) lo ≤ n → cursor.next ≤ n

theorem firstAtLeast_le_of_multiple {start period lower n : ℕ}
    (hstart : start ≤ n) (hlower : lower ≤ n) (hp : 0 < period)
    (hdvd : period ∣ n - start) :
    firstAtLeast start period lower ≤ n := by
  rcases hdvd with ⟨k, hk⟩
  unfold firstAtLeast
  split
  · exact hstart
  · have hsl : start ≤ lower := by omega
    have hsub : lower - start + start = lower := Nat.sub_add_cancel hsl
    have hk' : n - start = k * period := by simpa [Nat.mul_comm] using hk
    have hsubn : n - start + start = n := Nat.sub_add_cancel hstart
    have hbound : lower - start + period - 1 ≤ k * period + (period - 1) := by
      omega
    have hceil : (lower - start + period - 1) / period ≤ k :=
      (Nat.div_le_iff_le_mul_add_pred hp).2
        (by simpa [Nat.mul_comm] using hbound)
    have hprod : (lower - start + period - 1) / period * period ≤ k * period :=
      Nat.mul_le_mul_right period hceil
    omega

theorem firstAtLeast_le_of_progression {q r n lo : ℕ}
    (hq : Nat.Prime q) (h7 : 7 < q) (hr : r < wheelModulus)
    (hnq : q ∣ n) (hnr : n % wheelModulus = r % wheelModulus)
    (hlo : lo ≤ n) (hnbase : q * q ≤ n) :
    firstAtLeast (crtFirst q r) (wheelModulus * q) (max (q * q) lo) ≤ n := by
  let start := crtFirst q r
  let period := wheelModulus * q
  let lower := max (q * q) lo
  have hperiod : 0 < period := by
    dsimp [period]
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  have hstart : start ≤ n := by
    exact crtFirst_le_of_progression hq h7 hr hnq hnr hnbase
  have hperdvd : period ∣ n - start := by
    have hqsub : q ∣ n - start := Nat.dvd_sub hnq (crtFirst_dvd hq h7 hr)
    have hmod : start ≡ n [MOD wheelModulus] := by
      rw [Nat.ModEq]
      calc
        start % wheelModulus = r % wheelModulus := crtFirst_residue hr
        _ = n % wheelModulus := hnr.symm
    have hmod' : wheelModulus ∣ n - start :=
      (Nat.modEq_iff_dvd' hstart).mp hmod
    simpa [period, wheelModulus] using
      (prime_coprime_210 hq h7).mul_dvd_of_dvd_of_dvd hmod' hqsub
  have hlower : lower ≤ n := by
    dsimp [lower]
    exact max_le hnbase hlo
  apply firstAtLeast_le_of_multiple hstart hlower hperiod
  simpa [start, period] using hperdvd

theorem initialCursor_valid (lo q r : ℕ) (hq : Nat.Prime q) (h7 : 7 < q)
    (hr : r < wheelModulus) (hlo : lo ≤ q * q) :
    CursorValid lo (initialCursor q r) := by
  change Nat.Prime q ∧ 7 < q ∧ r < wheelModulus ∧
    q * q ≤ firstAtLeast (crtFirst q r) (210 * q) (q * q) ∧
    lo ≤ firstAtLeast (crtFirst q r) (210 * q) (q * q) ∧
    cursorProgression q r (firstAtLeast (crtFirst q r) (210 * q) (q * q)) ∧
    (∀ n, cursorProgression q r n →
      max (q * q) lo ≤ n →
        firstAtLeast (crtFirst q r) (210 * q) (q * q) ≤ n)
  have hp : 0 < wheelModulus * q := by
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  have hge := firstAtLeast_ge (crtFirst q r) (wheelModulus * q) (q * q) hp
  have hstart : crtFirst q r ≤ firstAtLeast (crtFirst q r)
      (wheelModulus * q) (q * q) :=
    (firstAtLeast_sub_dvd (crtFirst q r) (wheelModulus * q) (q * q) hp).1
  refine ⟨hq, h7, hr, ?_, ?_, ?_, ?_⟩
  · simpa [wheelModulus] using hge
  · exact le_trans hlo hge
  · rcases firstAtLeast_sub_dvd (crtFirst q r) (wheelModulus * q) (q * q) hp with
      ⟨_, hdvd⟩
    have hcrt := crtFirst_progression hq h7 hr
    rcases hdvd with ⟨k, hk⟩
    have hsum : firstAtLeast (crtFirst q r) (210 * q) (q * q) =
        crtFirst q r + 210 * q * k := by
      simpa [wheelModulus, Nat.mul_comm] using
        (show firstAtLeast (crtFirst q r) (wheelModulus * q) (q * q) =
          crtFirst q r + wheelModulus * q * k by omega)
    constructor
    · rcases hcrt.1 with ⟨a, ha⟩
      refine ⟨a + wheelModulus * k, ?_⟩
      rw [hsum, ha]
      simp [wheelModulus, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm]
    · rw [hsum, Nat.add_mod, crtFirst_residue hr]
      simp [wheelModulus, Nat.mul_mod]
  · intro n hn hnlow
    have hnq2 : q * q ≤ n := le_trans (le_max_left _ _) hnlow
    simpa [wheelModulus] using
      (firstAtLeast_le_of_progression hq h7 hr hn.1 hn.2 hnq2 hnq2)

theorem cursorProgression_add_period {q r n : ℕ}
    (hn : cursorProgression q r n) :
    cursorProgression q r (n + wheelModulus * q) := by
  rcases hn.1 with ⟨k, hk⟩
  constructor
  · refine ⟨k + wheelModulus, ?_⟩
    rw [hk]
    simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  · rw [Nat.add_mod, hn.2]
    simp [wheelModulus]

theorem period_dvd_sub_of_progressions {q r a b : ℕ}
    (hq : Nat.Prime q) (h7 : 7 < q)
    (ha : cursorProgression q r a) (hb : cursorProgression q r b)
    (hab : a ≤ b) : wheelModulus * q ∣ b - a := by
  have hqsub : q ∣ b - a := Nat.dvd_sub hb.1 ha.1
  have hmod : a ≡ b [MOD wheelModulus] := by
    rw [Nat.ModEq]
    exact ha.2.trans hb.2.symm
  have hmod' : wheelModulus ∣ b - a :=
    (Nat.modEq_iff_dvd' hab).mp hmod
  exact (prime_coprime_210 hq h7).mul_dvd_of_dvd_of_dvd hmod' hqsub

theorem strikeCursorStep_valid {lo hi : ℕ} (hlohi : lo ≤ hi)
    {flags : ByteArray} {cursor : StrikeCursor} (hcursor : CursorValid lo cursor) :
    CursorValid hi (strikeCursorStep flags lo hi cursor).2 := by
  rcases hcursor with ⟨hq, h7, hr, hq2, hnext, hprog, hleast⟩
  have hp : 0 < wheelModulus * cursor.q := by
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  have hstart : firstAtLeast cursor.next (210 * cursor.q) lo = cursor.next := by
    simpa [wheelModulus] using
      firstAtLeast_eq_of_ge cursor.next (wheelModulus * cursor.q) lo hnext
  have hstep : CursorValid hi
      { cursor with next := cursor.next +
          strikeCount cursor.next hi (210 * cursor.q) * (210 * cursor.q) } := by
    have hnewhi : hi ≤ cursor.next + strikeCount cursor.next hi
        (210 * cursor.q) * (210 * cursor.q) :=
      strikeCount_ge cursor.next hi (210 * cursor.q)
        (by simpa [wheelModulus] using hp)
    have hnewprog : cursorProgression cursor.q cursor.residue
        (cursor.next + strikeCount cursor.next hi (210 * cursor.q) *
          (210 * cursor.q)) := by
      induction strikeCount cursor.next hi (210 * cursor.q) with
      | zero => simpa using hprog
      | succ k ih =>
          simpa [wheelModulus, Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            cursorProgression_add_period ih
    refine ⟨hq, h7, hr, ?_, hnewhi, hnewprog, ?_⟩
    · change cursor.q * cursor.q ≤ cursor.next +
        strikeCount cursor.next hi (210 * cursor.q) * (210 * cursor.q)
      exact le_trans hq2 (by omega)
    · intro n hn hnlow
      have hq2n : cursor.q * cursor.q ≤ n := le_trans (le_max_left _ _) hnlow
      have hnextn : cursor.next ≤ n := by
        apply hleast n hn
        exact max_le hq2n
          (le_trans hlohi (le_trans (le_max_right _ _) hnlow))
      have hperdvd := period_dvd_sub_of_progressions hq h7 hprog hn hnextn
      exact strikeCount_le_of_multiple hnextn
        (le_trans (le_max_right _ _) hnlow)
        (by simpa [wheelModulus] using hp) hperdvd
  simpa [strikeCursorStep, hstart, wheelModulus] using hstep

end Gap6
