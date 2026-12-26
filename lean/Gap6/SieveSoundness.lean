import Gap6.SieveSemantics

namespace Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

def AllCursorValid (lo : ℕ) (a : Array StrikeCursor) : Prop :=
  ∀ i, i < a.size → CursorValid lo a[i]!

def WheelCursorValid (lo : ℕ) (cursor : StrikeCursor) : Prop :=
  CursorValid lo cursor ∧ residueRank cursor.residue < 48

def AllWheelCursorValid (lo : ℕ) (a : Array StrikeCursor) : Prop :=
  ∀ j, j < a.size → WheelCursorValid lo a[j]!

def MixedWheelCursorValid (lo hi i : ℕ) (a : Array StrikeCursor) : Prop :=
  ∀ j, j < a.size →
    (j < i → WheelCursorValid hi a[j]!) ∧
    (i ≤ j → WheelCursorValid lo a[j]!)

theorem globalSlot_injective_represented {a b : ℕ}
    (ha : represented a) (hb : represented b)
    (hslot : globalSlot a = globalSlot b) : a = b := by
  rcases ha with ⟨ha8, hares⟩
  rcases hb with ⟨hb8, hbres⟩
  unfold globalSlot at hslot
  generalize hqa : a / wheelModulus = qa
  generalize hra : a % wheelModulus = ra
  generalize hqb : b / wheelModulus = qb
  generalize hrb : b % wheelModulus = rb
  rw [hqa, hra, hqb, hrb] at hslot
  have hral : ra < wheelModulus := by
    rw [← hra]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hrbl : rb < wheelModulus := by
    rw [← hrb]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hrad : a = ra + wheelModulus * qa := by
    rw [← hra, ← hqa]
    exact (Nat.mod_add_div a wheelModulus).symm
  have hrbd : b = rb + wheelModulus * qb := by
    rw [← hrb, ← hqb]
    exact (Nat.mod_add_div b wheelModulus).symm
  have hram : residueRank ra < 48 := by
    have h := hares
    rw [hra] at h
    exact of_decide_eq_true (by simpa [isWheelResidue] using h)
  have hrbm : residueRank rb < 48 := by
    have h := hbres
    rw [hrb] at h
    exact of_decide_eq_true (by simpa [isWheelResidue] using h)
  have hq : qa = qb := by
    by_contra hne
    by_cases hlt : qa < qb
    · have : residueRank ra + qa * 48 < residueRank rb + qb * 48 := by omega
      omega
    · have hlt' : qb < qa := by omega
      have : residueRank rb + qb * 48 < residueRank ra + qa * 48 := by omega
      omega
  subst qb
  have hrank : residueRank ra = residueRank rb := by omega
  have hr : ra = rb := by
    obtain ⟨ia, haeq, hia⟩ := residueRank_mem_index hral hram
    obtain ⟨ib, hbeq, hib⟩ := residueRank_mem_index hrbl hrbm
    have hindex : ia.1 = ib.1 := by omega
    have hvalues : wheelResidues[ia.1]! = wheelResidues[ib.1]! := by
      simpa [hindex]
    calc
      ra = wheelResidues[ia.1]! := haeq.symm
      _ = wheelResidues[ib.1]! := hvalues
      _ = rb := hbeq
  rw [hrad, hrbd, hr, hq]

theorem flagSet_zero_preserved {flags : ByteArray} {i j : ℕ}
    (hi : i < flags.size) (hj : j < flags.size)
    (hzero : flagValue flags j = 0) :
    flagValue (flagSet flags i) j = 0 := by
  by_cases hij : i = j
  · subst j
    exact flagSet_get_self flags hi
  · unfold flagValue flagSet
    cases flags with
    | mk data =>
      exact (Array.getElem!_set!_ne data i j 0 hij).trans hzero

theorem flagSet_one_preserved {flags : ByteArray} {i j : ℕ}
    (hj : j < flags.size) (hone : flagValue flags j = 1)
    (hne : i ≠ j) :
    flagValue (flagSet flags i) j = 1 := by
  unfold flagValue flagSet
  cases flags with
  | mk data =>
    exact (Array.getElem!_set!_ne data i j 0 hne).trans hone

theorem flagSet_zero_preserved_any {flags : ByteArray} {i j : ℕ}
    (hj : j < flags.size) (hzero : flagValue flags j = 0) :
    flagValue (flagSet flags i) j = 0 := by
  by_cases hi : i < flags.size
  · exact flagSet_zero_preserved hi hj hzero
  · unfold flagValue flagSet
    cases flags with
    | mk data =>
      have hi' : ¬ i < data.size := by
        change ¬ i < data.size at hi
        exact hi
      have hne : i ≠ j := by
        intro hij
        subst j
        exact hi' hj
      change (data.set! i 0)[j]! = 0
      exact (Array.getElem!_set!_ne data i j 0 hne).trans hzero

theorem flagSet_one_preserved_any {flags : ByteArray} {i j : ℕ}
    (hj : j < flags.size) (hone : flagValue flags j = 1)
    (hne : i ≠ j) :
    flagValue (flagSet flags i) j = 1 := by
  by_cases hi : i < flags.size
  · exact flagSet_one_preserved hj hone hne
  · unfold flagValue flagSet
    cases flags with
    | mk data =>
      have hi' : ¬ i < data.size := by
        change ¬ i < data.size at hi
        exact hi
      have hne' : i ≠ j := by
        intro hij
        subst j
        exact hi' hj
      change (data.set! i 0)[j]! = 1
      exact (Array.getElem!_set!_ne data i j 0 hne').trans hone

theorem flagSet_preserves_of_ne {flags : ByteArray} {i j : ℕ}
    (hne : i ≠ j) :
    flagValue (flagSet flags i) j = flagValue flags j := by
  unfold flagValue flagSet
  cases flags with
  | mk data =>
    exact Array.getElem!_set!_ne data i j 0 hne

theorem markProgression_loop_size
    (lo period : ℕ) (flags : ByteArray) (next count : ℕ) :
    (markProgression.loop lo period flags next count).size = flags.size := by
  induction count generalizing flags next with
  | zero => rfl
  | succ count ih =>
      unfold markProgression.loop
      rw [ih]
      simp [flagSet]

theorem markProgression_size
    (flags : ByteArray) (lo hi q next : ℕ) :
    (markProgression flags lo hi q next).size = flags.size := by
  unfold markProgression
  exact markProgression_loop_size lo (210 * q) flags next
    (strikeCount next hi (210 * q))

theorem markProgression_loop_zero_or_one
    (lo period : ℕ) (flags : ByteArray)
    (next count target : ℕ) (htarget : target < flags.size)
    (hvalue : flagValue flags target = 0 ∨ flagValue flags target = 1)
    (hidx : ∀ k, k < count →
      localSlot lo (next + k * period) < flags.size) :
    flagValue (markProgression.loop lo period flags next count) target = 0 ∨
      flagValue (markProgression.loop lo period flags next count) target = 1 := by
  induction count generalizing flags next with
  | zero => simpa [markProgression.loop] using hvalue
  | succ count ih =>
      unfold markProgression.loop
      apply ih (flags := flagSet flags (localSlot lo next))
        (next := next + period)
      · have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
          simp [flagSet]
        simpa [hsize] using htarget
      · have hvalue' :
            flagValue (flagSet flags (localSlot lo next)) target = 0 ∨
              flagValue (flagSet flags (localSlot lo next)) target = 1 := by
          by_cases hne : localSlot lo next = target
          · have hidx0 : localSlot lo next < flags.size := by
              simpa using hidx 0 (by omega)
            left
            rw [← hne]
            exact flagSet_get_self flags hidx0
          · rw [flagSet_preserves_of_ne hne]
            exact hvalue
        exact hvalue'
      · intro k hk
        have hk' : k + 1 < count + 1 := by omega
        have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
          simp [flagSet]
        rw [hsize]
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          Nat.add_mul, Nat.mul_add] using hidx (k + 1) hk'

theorem markProgression_loop_preserves_of_no_hit
    (lo period : ℕ) (flags : ByteArray)
    (next count target : ℕ) (htarget : target < flags.size)
    (hidx : ∀ k, k < count →
      localSlot lo (next + k * period) < flags.size)
    (hne : ∀ k, k < count →
      localSlot lo (next + k * period) ≠ target) :
    flagValue (markProgression.loop lo period flags next count) target =
      flagValue flags target := by
  induction count generalizing flags next with
  | zero => simpa [markProgression.loop]
  | succ count ih =>
      unfold markProgression.loop
      have hrec := ih (flags := flagSet flags (localSlot lo next))
        (next := next + period)
        (by
          have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
            simp [flagSet]
          simpa [hsize] using htarget)
        (by
          intro k hk
          have hk' : k + 1 < count + 1 := by omega
          have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
            simp [flagSet]
          rw [hsize]
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
            Nat.add_mul, Nat.mul_add] using hidx (k + 1) hk')
        (by
          intro k hk
          have hk' : k + 1 < count + 1 := by omega
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
            Nat.add_mul, Nat.mul_add] using hne (k + 1) hk')
      have hne0 : localSlot lo next ≠ target := by
        simpa using hne 0 (by omega)
      exact hrec.trans (flagSet_preserves_of_ne hne0)

theorem markProgression_loop_zero_of_zero (lo period : ℕ) (flags : ByteArray)
    (next count target : ℕ) (htarget : target < flags.size)
    (hzero : flagValue flags target = 0) :
    flagValue (markProgression.loop lo period flags next count) target = 0 := by
  induction count generalizing flags next with
  | zero => simpa [markProgression.loop]
  | succ count ih =>
      unfold markProgression.loop
      apply ih (flags := flagSet flags (localSlot lo next))
        (next := next + period)
      · have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
          simp [flagSet]
        simpa [hsize] using htarget
      · exact flagSet_zero_preserved_any htarget hzero

theorem markProgression_loop_zero {flags : ByteArray} (lo hi q next : ℕ)
    (target : ℕ) (count : ℕ) (htarget : target < flags.size)
    (hidx : ∀ k, k < count → localSlot lo (next + k * (210 * q)) < flags.size)
    (hwitness : ∃ k, k < count ∧ target = localSlot lo (next + k * (210 * q))) :
    flagValue ((markProgression.loop lo (210 * q) flags next count)) target = 0 := by
  induction count generalizing flags next with
  | zero =>
      rcases hwitness with ⟨k, hk, _⟩
      omega
  | succ count ih =>
      rcases hwitness with ⟨k, hk, heq⟩
      cases k with
      | zero =>
          unfold markProgression.loop
          have hi : localSlot lo next < flags.size := by
            simpa [Nat.zero_mul, Nat.add_zero] using hidx 0 (by omega)
          apply markProgression_loop_zero_of_zero lo (210 * q)
            (flagSet flags (localSlot lo next)) (next + 210 * q) count target
          · have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
              simp [flagSet]
            simpa [hsize] using htarget
          · have heq' : target = localSlot lo next := by
              simpa [Nat.zero_mul, Nat.add_zero] using heq
            rw [heq']
            exact flagSet_get_self flags hi
      | succ k =>
          unfold markProgression.loop
          apply ih (flags := flagSet flags (localSlot lo next))
            (next := next + 210 * q)
          · have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
              simp [flagSet]
            simpa [hsize] using htarget
          · intro j hj
            have hj' : j + 1 < count + 1 := by omega
            have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
              simp [flagSet]
            rw [hsize]
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
              Nat.add_mul, Nat.mul_add] using hidx (j + 1) hj'
          · refine ⟨k, by omega, ?_⟩
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
              Nat.add_mul, Nat.mul_add] using heq

theorem markProgression_loop_one_of_no_hit
    (lo period : ℕ) (flags : ByteArray) (next count target : ℕ)
    (htarget : target < flags.size) (hidx : ∀ k, k < count →
      localSlot lo (next + k * period) < flags.size)
    (hne : ∀ k, k < count → localSlot lo (next + k * period) ≠ target)
    (hone : flagValue flags target = 1) :
    flagValue (markProgression.loop lo period flags next count) target = 1 := by
  induction count generalizing flags next with
  | zero => simpa [markProgression.loop]
  | succ count ih =>
      unfold markProgression.loop
      apply ih (flags := flagSet flags (localSlot lo next))
        (next := next + period)
      · have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
          simp [flagSet]
        simpa [hsize] using htarget
      · intro k hk
        have hk' : k + 1 < count + 1 := by omega
        have hsize : (flagSet flags (localSlot lo next)).size = flags.size := by
          simp [flagSet]
        rw [hsize]
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          Nat.add_mul, Nat.mul_add] using hidx (k + 1) hk'
      · intro k hk
        have hk' : k + 1 < count + 1 := by omega
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          Nat.add_mul, Nat.mul_add] using hne (k + 1) hk'
      · have hne0 : localSlot lo next ≠ target := by
          simpa using hne 0 (by omega)
        exact flagSet_one_preserved_any htarget hone hne0

theorem basePrime_mem_iff {q limit : ℕ} :
    q ∈ executableBasePrimesBelow limit ↔ Nat.Prime q ∧ q < limit := by
  simp only [executableBasePrimesBelow, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  exact and_comm

theorem array_set_preserves_cursor {P : StrikeCursor → Prop}
    (a : Array StrikeCursor) (i : ℕ) (x : StrikeCursor) (hi : i < a.size)
    (hP : P x) (hall : ∀ j, j < a.size → P a[j]!) :
    ∀ j, j < (a.set! i x).size → P (a.set! i x)[j]! := by
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [Array.getElem!_set!_self a i x hi]
    exact hP
  · rw [Array.getElem!_set!_ne a i j x (Ne.symm hji)]
    exact hall j (by simpa using hj)

theorem array_push_preserves_cursor {P : StrikeCursor → Prop}
    (a : Array StrikeCursor) (x : StrikeCursor) (hP : P x)
    (hall : ∀ j, j < a.size → P a[j]!) :
    ∀ j, j < (a.push x).size → P (a.push x)[j]! := by
  intro j hj
  by_cases hlast : j = a.size
  · subst j
    have hsize : (a.push x).size = a.size + 1 := by simp
    have heq : (a.push x)[a.size]'(by rw [hsize]; omega) = x :=
      Array.getElem_push_eq
    have hbang : (a.push x)[a.size]! = x := by
      rw [Array.getElem!_eq_getD]
      rw [Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_getElem (by rw [hsize]; omega)]
      simpa using heq
    rw [hbang]
    exact hP
  · have hsize : (a.push x).size = a.size + 1 := by simp
    have hj' : j < a.size := by rw [hsize] at hj; omega
    have hpush : j < (a.push x).size := by rw [hsize]; omega
    have heq : (a.push x)[j]'hpush = a[j]'hj' := Array.getElem_push_lt hj'
    have hbang : (a.push x)[j]! = a[j]! := by
      rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_getElem hpush, Array.getElem?_eq_getElem hj']
      simpa using heq
    rw [hbang]
    exact hall j hj'

theorem appendPrimeCursors_valid (q : ℕ) (hq : Nat.Prime q)
    (h7 : 7 < q) (hlo : prefixLower ≤ q * q)
    (a : Array StrikeCursor) (ha : AllCursorValid prefixLower a) :
    AllCursorValid prefixLower (appendPrimeCursors a q) := by
  unfold appendPrimeCursors
  have hloop : ∀ (i : ℕ) (a : Array StrikeCursor),
      AllCursorValid prefixLower a →
        AllCursorValid prefixLower (appendPrimeCursors.loop q i a) := by
    intro i a ha
    induction hd : 48 - i using Nat.strong_induction_on generalizing i a with
    | h d ih =>
      unfold appendPrimeCursors.loop
      split
      · have hi : i < 48 := by assumption
        have hnext : AllCursorValid prefixLower
            (a.push (initialCursor q wheelResidues[i]!)) := by
          apply array_push_preserves_cursor
          · apply initialCursor_valid prefixLower q wheelResidues[i]!
            · exact hq
            · exact h7
            · exact wheelResidue_lt ⟨i, hi⟩
            · exact hlo
          · exact ha
        exact ih (48 - (i + 1)) (by omega) (i + 1)
          (a.push (initialCursor q wheelResidues[i]!)) hnext rfl
      · simpa [appendPrimeCursors.loop] using ha
  exact hloop 0 a ha

theorem appendPrimeCursors_wheel_valid (q : ℕ) (hq : Nat.Prime q)
    (h7 : 7 < q) (hlo : prefixLower ≤ q * q)
    (a : Array StrikeCursor) (ha : AllWheelCursorValid prefixLower a) :
    AllWheelCursorValid prefixLower (appendPrimeCursors a q) := by
  unfold appendPrimeCursors
  have hloop : ∀ (i : ℕ) (a : Array StrikeCursor),
      AllWheelCursorValid prefixLower a →
        AllWheelCursorValid prefixLower (appendPrimeCursors.loop q i a) := by
    intro i a ha
    induction hd : 48 - i using Nat.strong_induction_on generalizing i a with
    | h d ih =>
      unfold appendPrimeCursors.loop
      split
      · have hi : i < 48 := by assumption
        have hcursor : WheelCursorValid prefixLower
            (initialCursor q wheelResidues[i]!) := by
          constructor
          · exact initialCursor_valid prefixLower q wheelResidues[i]!
              hq h7 (wheelResidue_lt ⟨i, hi⟩) hlo
          · exact wheelResidue_rank_lt ⟨i, hi⟩
        have hnext : AllWheelCursorValid prefixLower
            (a.push (initialCursor q wheelResidues[i]!)) := by
          apply array_push_preserves_cursor
          · exact hcursor
          · exact ha
        exact ih (48 - (i + 1)) (by omega) (i + 1)
          (a.push (initialCursor q wheelResidues[i]!)) hnext rfl
      · simpa [appendPrimeCursors.loop] using ha
  exact hloop 0 a ha

theorem fold_cursors_wheel_valid_aux (limit : ℕ) :
    ∀ (xs : List ℕ) (a : Array StrikeCursor),
      AllWheelCursorValid prefixLower a →
      (∀ q ∈ xs, Nat.Prime q ∧ q < limit) →
      AllWheelCursorValid prefixLower
        (xs.foldl
          (fun cursors q => if 7 < q then appendPrimeCursors cursors q else cursors) a) := by
  intro xs
  induction xs with
  | nil =>
      intro a ha hq
      simpa using ha
  | cons q qs ih =>
      intro a ha hq
      simp only [List.foldl]
      have hq' := hq q (by simp)
      have hqs : ∀ r ∈ qs, Nat.Prime r ∧ r < limit := by
        intro r hr
        exact hq r (by simp [hr])
      by_cases h7 : 7 < q
      · simp only [if_pos h7]
        apply ih (appendPrimeCursors a q)
        · refine appendPrimeCursors_wheel_valid q hq'.1 h7 ?_ a ha
          have hq2 : 2 ≤ q := hq'.1.two_le
          norm_num [prefixLower]
          nlinarith
        · exact hqs
      · simp only [if_neg h7]
        exact ih a ha hqs

theorem fold_cursors_valid_aux (limit : ℕ) :
    ∀ (xs : List ℕ) (a : Array StrikeCursor),
      AllCursorValid prefixLower a →
      (∀ q ∈ xs, Nat.Prime q ∧ q < limit) →
      AllCursorValid prefixLower
        (xs.foldl
          (fun cursors q => if 7 < q then appendPrimeCursors cursors q else cursors) a) := by
  intro xs
  induction xs with
  | nil =>
      intro a ha hq
      simpa using ha
  | cons q qs ih =>
      intro a ha hq
      simp only [List.foldl]
      have hq' := hq q (by simp)
      have hqs : ∀ r ∈ qs, Nat.Prime r ∧ r < limit := by
        intro r hr
        exact hq r (by simp [hr])
      by_cases h7 : 7 < q
      · simp only [if_pos h7]
        apply ih (appendPrimeCursors a q)
        · refine appendPrimeCursors_valid q hq'.1 h7 ?_ a ha
          have hq2 : 2 ≤ q := by omega
          norm_num [prefixLower]
          nlinarith
        · exact hqs
      · simp only [if_neg h7]
        exact ih a ha hqs

theorem strikeCursorStep_wheel_valid {lo hi : ℕ}
    (hlohi : lo ≤ hi) {flags : ByteArray} {cursor : StrikeCursor}
    (hc : WheelCursorValid lo cursor) :
    WheelCursorValid hi (strikeCursorStep flags lo hi cursor).2 := by
  constructor
  · exact strikeCursorStep_valid hlohi hc.1
  · simpa [strikeCursorStep] using hc.2

theorem array_set_mixed_valid {lo hi i : ℕ} (a : Array StrikeCursor)
    (x : StrikeCursor) (hx : WheelCursorValid hi x)
    (hm : MixedWheelCursorValid lo hi i a) (hiidx : i < a.size) :
    MixedWheelCursorValid lo hi (i + 1) (a.set! i x) := by
  intro j hj
  have hsize : (a.set! i x).size = a.size := by simp
  have hj' : j < a.size := by simpa [hsize] using hj
  constructor
  · intro hlt
    by_cases hji : j = i
    · subst j
      rw [Array.getElem!_set!_self a i x hiidx]
      exact hx
    · rw [Array.getElem!_set!_ne a i j x (Ne.symm hji)]
      exact (hm j hj').1 (by omega)
  · intro hge
    by_cases hji : j = i
    · subst j
      omega
    · rw [Array.getElem!_set!_ne a i j x (Ne.symm hji)]
      exact (hm j hj').2 (by omega)

theorem strikeStateStep_loop_mixed {lo hi : ℕ} (hlohi : lo ≤ hi) :
    ∀ (i : ℕ) (flags : ByteArray) (cursors : Array StrikeCursor),
      MixedWheelCursorValid lo hi i cursors →
      MixedWheelCursorValid lo hi cursors.size
        (strikeStateStep.loop lo hi i flags cursors).2 := by
  intro i flags cursors hm
  induction hd : cursors.size - i using Nat.strong_induction_on
      generalizing i flags cursors with
  | h d ih =>
      unfold strikeStateStep.loop
      split
      · have hiidx : i < cursors.size := by assumption
        have hcur : WheelCursorValid lo cursors[i]! := by
          exact (hm i hiidx).2 (by omega)
        let stepped := strikeCursorStep flags lo hi cursors[i]!
        have hstep : WheelCursorValid hi stepped.2 :=
          strikeCursorStep_wheel_valid hlohi hcur
        have hm' : MixedWheelCursorValid lo hi (i + 1)
            (cursors.set! i stepped.2) := by
          exact array_set_mixed_valid cursors stepped.2 hstep hm hiidx
        have hrec := ih (cursors.size - (i + 1)) (by omega) (i + 1)
          stepped.1 (cursors.set! i stepped.2) hm' (by simp)
        dsimp [stepped] at hrec ⊢
        have hsize :
            (cursors.setIfInBounds i (strikeCursorStep flags lo hi cursors[i]!).2).size =
              cursors.size := by simp
        rw [hsize] at hrec
        exact hrec
      ·
        dsimp only
        intro j hj
        have hji : j < i := by omega
        exact ⟨fun _ => (hm j hj).1 hji, by omega⟩

theorem strikeStateStep_loop_cursor_size
    (lo hi i : ℕ) (flags : ByteArray) (cursors : Array StrikeCursor) :
    (strikeStateStep.loop lo hi i flags cursors).2.size = cursors.size := by
  induction hd : cursors.size - i using Nat.strong_induction_on
      generalizing i flags cursors with
  | h d ih =>
      unfold strikeStateStep.loop
      split
      · have hiidx : i < cursors.size := by assumption
        have hrec := ih (cursors.size - (i + 1)) (by omega) (i + 1)
          (strikeCursorStep flags lo hi cursors[i]!).1
          (cursors.set! i (strikeCursorStep flags lo hi cursors[i]!).2)
        have hset :
            (cursors.setIfInBounds i
              (strikeCursorStep flags lo hi cursors[i]!).2).size = cursors.size := by
          simp
        simpa [hset] using hrec
      · rfl

theorem cursorProgression_iter {q r n k : ℕ}
    (h : cursorProgression q r n) :
    cursorProgression q r (n + k * (wheelModulus * q)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      simpa [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        cursorProgression_add_period ih

theorem progression_represented {lo hi q r n : ℕ}
    (hq : Nat.Prime q) (h7 : 7 < q) (hr : r < wheelModulus)
    (hrank : residueRank r < 48)
    (hprog : cursorProgression q r n)
    (hq2 : q * q ≤ n) (hlo : lo ≤ n) (hhi : n < hi) :
    represented n := by
  constructor
  · have hqle : q ≤ q * q := by nlinarith [hq.two_le]
    omega
  · have hres : isWheelResidue r = true := by
      simp [isWheelResidue, hrank]
    have hmod : r % wheelModulus = r := Nat.mod_eq_of_lt hr
    rw [hprog.2]
    simpa [hmod] using hres

theorem markProgression_clears_cursor
    {lo hi target : ℕ} (hlohi : lo ≤ hi)
    {cursor : StrikeCursor} (hc : WheelCursorValid lo cursor)
    (htarget : represented target) (htlo : lo ≤ target) (hthi : target < hi)
    (hdiv : cursor.q ∣ target) (hbase : cursor.q * cursor.q ≤ target)
    (hres : target % wheelModulus = cursor.residue % wheelModulus) :
    flagValue (markProgression (emptyFlags lo hi) lo hi cursor.q cursor.next)
      (localSlot lo target) = 0 := by
  rcases hc.1 with ⟨hq, h7, hr, hq2next, hnext, hprog, hleast⟩
  have hperiod : 0 < wheelModulus * cursor.q := by
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  have htargetprog : cursorProgression cursor.q cursor.residue target :=
    ⟨hdiv, hres⟩
  have hnextTarget : cursor.next ≤ target := by
    apply hleast target htargetprog
    exact max_le hbase htlo
  have hperdvd := period_dvd_sub_of_progressions hq h7 hprog htargetprog hnextTarget
  rcases hperdvd with ⟨k, hk⟩
  have heq : target = cursor.next + k * (wheelModulus * cursor.q) := by
    calc
      target = target - cursor.next + cursor.next :=
        (Nat.sub_add_cancel hnextTarget).symm
      _ = (wheelModulus * cursor.q) * k + cursor.next := by rw [hk]
      _ = cursor.next + k * (wheelModulus * cursor.q) := by
        rw [Nat.add_comm, Nat.mul_comm]
  let count := strikeCount cursor.next hi (wheelModulus * cursor.q)
  have hklt : k < count := by
    dsimp [count]
    by_contra hnot
    have hkge : strikeCount cursor.next hi (wheelModulus * cursor.q) ≤ k := by
      omega
    have hmul : strikeCount cursor.next hi (wheelModulus * cursor.q) *
        (wheelModulus * cursor.q) ≤
        k * (wheelModulus * cursor.q) :=
      Nat.mul_le_mul_right _ hkge
    have hfinish := strikeCount_ge cursor.next hi (wheelModulus * cursor.q) hperiod
    have hupper : cursor.next + k * (wheelModulus * cursor.q) < hi := by
      simpa [heq] using hthi
    omega
  have hidx : ∀ j, j < count →
      localSlot lo (cursor.next + j * (wheelModulus * cursor.q)) <
        (emptyFlags lo hi).size := by
    intro j hj
    have hnhi : cursor.next + j * (wheelModulus * cursor.q) < hi := by
      exact strikeCount_below cursor.next hi (wheelModulus * cursor.q) hperiod hj
    have hnprog : cursorProgression cursor.q cursor.residue
        (cursor.next + j * (wheelModulus * cursor.q)) :=
      cursorProgression_iter hprog
    have hnrep : represented (cursor.next + j * (wheelModulus * cursor.q)) := by
      apply progression_represented hq h7 hr
        (by exact hc.2) hnprog
      · exact le_trans hq2next (by omega)
      · exact le_trans hnext (by omega)
      · exact hnhi
    have hslot := localSlot_lt_slotCount_of_represented
      (le_trans hnext (by omega)) hnhi hnrep
    have hsize : (emptyFlags lo hi).size = slotCount lo hi := by
      change (Array.replicate (slotCount lo hi) 1).size = slotCount lo hi
      simp
    rw [hsize]
    exact hslot
  have htidx : localSlot lo target < (emptyFlags lo hi).size := by
    have hslot := localSlot_lt_slotCount_of_represented htlo hthi htarget
    have hsize : (emptyFlags lo hi).size = slotCount lo hi := by
      change (Array.replicate (slotCount lo hi) 1).size = slotCount lo hi
      simp
    rw [hsize]
    exact hslot
  have hzero := markProgression_loop_zero lo hi cursor.q cursor.next
    (localSlot lo target) count htidx hidx ⟨k, hklt, ?_⟩
  · simpa [markProgression, count, wheelModulus] using hzero
  · rw [heq]
    simp [wheelModulus]

end Gap6
