import Gap6.SieveSoundness

namespace Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! The production strike state is proved correct in two layers.  The
    preceding file proves the cursor and marking primitives; this file
    supplies the finite initial state and composes those primitives into the
    per-segment sieve theorem.  No generated prime table is used here. -/

def HasCursor (a : Array StrikeCursor) (q r : ℕ) : Prop :=
  ∃ i, i < a.size ∧ a[i]!.q = q ∧ a[i]!.residue = r

def CursorFamilyFor (required : List ℕ) (a : Array StrikeCursor) : Prop :=
  ∀ q r, q ∈ required → Nat.Prime q → 7 < q → r < wheelModulus →
    residueRank r < 48 → HasCursor a q r

theorem array_push_has_new (a : Array StrikeCursor) (x : StrikeCursor) :
    HasCursor (a.push x) x.q x.residue := by
  refine ⟨a.size, by simp, ?_, ?_⟩
  · have hbang : (a.push x)[a.size]! = x := by
      rw [Array.getElem!_eq_getD]
      rw [Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_getElem (by simp)]
      simpa using (Array.getElem_push_eq (xs := a) (x := x))
    rw [hbang]
  · have hbang : (a.push x)[a.size]! = x := by
      rw [Array.getElem!_eq_getD]
      rw [Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_getElem (by simp)]
      simpa using (Array.getElem_push_eq (xs := a) (x := x))
    rw [hbang]

theorem array_push_has_old {a : Array StrikeCursor} {x : StrikeCursor}
    {q r i : ℕ} (hi : i < a.size)
    (hqi : a[i]!.q = q) (hri : a[i]!.residue = r) :
    HasCursor (a.push x) q r := by
  refine ⟨i, ?_, ?_, ?_⟩
  · simp
    omega
  · have hpush : i < (a.push x).size := by simp; omega
    have heq : (a.push x)[i]'hpush = a[i]'hi :=
      Array.getElem_push_lt hi
    have hbang : (a.push x)[i]! = a[i]! := by
      rw [getElem!_pos (a.push x) i hpush, getElem!_pos a i hi]
      exact heq
    rw [hbang]
    exact hqi
  · have hpush : i < (a.push x).size := by simp; omega
    have heq : (a.push x)[i]'hpush = a[i]'hi :=
      Array.getElem_push_lt hi
    have hbang : (a.push x)[i]! = a[i]! := by
      rw [getElem!_pos (a.push x) i hpush, getElem!_pos a i hi]
      exact heq
    rw [hbang]
    exact hri

theorem array_push_preserves_family (required : List ℕ)
    (a : Array StrikeCursor) (x : StrikeCursor)
    (ha : CursorFamilyFor required a) : CursorFamilyFor required (a.push x) := by
  intro q r hreq hq h7 hr hrank
  rcases ha q r hreq hq h7 hr hrank with ⟨i, hi, hqi, hri⟩
  exact array_push_has_old hi hqi hri

def CursorFamilyUpTo (required : List ℕ) (q i : ℕ)
    (a : Array StrikeCursor) : Prop :=
  ∀ q' r, q' ∈ required ++ [q] → Nat.Prime q' → 7 < q' →
    r < wheelModulus → residueRank r < 48 →
    (q' ≠ q → HasCursor a q' r) ∧
    (q' = q → residueRank r < i → HasCursor a q r)

theorem cursorFamilyUpTo_zero (required : List ℕ) (q : ℕ)
    (a : Array StrikeCursor) (ha : CursorFamilyFor required a) :
    CursorFamilyUpTo required q 0 a := by
  intro q' r hmem hq' h7 hr hrank
  have hreq_of_ne : ∀ hne : q' ≠ q, q' ∈ required := by
    intro hne
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hreq | heq
    · exact hreq
    · exact (hne heq).elim
  constructor
  · intro hne
    exact ha q' r (hreq_of_ne hne) hq' h7 hr hrank
  · intro _ hlt
    omega

theorem cursorFamilyUpTo_push (required : List ℕ) (q i : ℕ)
    (a : Array StrikeCursor) (hi : i < 48)
    (ha : CursorFamilyUpTo required q i a) :
    CursorFamilyUpTo required q (i + 1)
      (a.push (initialCursor q wheelResidues[i]!)) := by
  intro q' r hmem hq' h7 hr hrank
  have hold (h : HasCursor a q' r) :
      HasCursor (a.push (initialCursor q wheelResidues[i]!)) q' r := by
    rcases h with ⟨j, hj, hqj, hrj⟩
    exact array_push_has_old hj hqj hrj
  constructor
  · intro hne
    exact hold ((ha q' r hmem hq' h7 hr hrank).1 hne)
  · intro hsame hlt
    subst q'
    by_cases hlt' : residueRank r < i
    · exact hold ((ha q r hmem hq' h7 hr hrank).2 rfl hlt')
    · have hrank_eq : residueRank r = i := by omega
      obtain ⟨j, hjval, hjrank⟩ := residueRank_mem_index hr hrank
      have hji : j.1 = i := by omega
      have hres : wheelResidues[i]! = r := by
        simpa [hji] using hjval
      have hnew := array_push_has_new a (initialCursor q wheelResidues[i]!)
      rcases hnew with ⟨jnew, hjnew, hqnew, hrnew⟩
      refine ⟨jnew, hjnew, hqnew, ?_⟩
      simpa [initialCursor] using hrnew.trans hres

theorem appendPrimeCursors_family_up_to (required : List ℕ)
    (q : ℕ) (a : Array StrikeCursor) (ha : CursorFamilyFor required a) :
    CursorFamilyUpTo required q 48 (appendPrimeCursors a q) := by
  unfold appendPrimeCursors
  have hloop : ∀ (i : ℕ) (a : Array StrikeCursor),
      i ≤ 48 → CursorFamilyUpTo required q i a →
        CursorFamilyUpTo required q 48 (appendPrimeCursors.loop q i a) := by
    intro i a hile ha'
    induction hd : 48 - i using Nat.strong_induction_on generalizing i a with
    | h d ih =>
        unfold appendPrimeCursors.loop
        split
        · have hi : i < 48 := by assumption
          have hnext := cursorFamilyUpTo_push required q i a hi ha'
          exact ih (48 - (i + 1)) (by omega) (i + 1)
            (a.push (initialCursor q wheelResidues[i]!)) (by omega)
            hnext rfl
        · have hi48 : i = 48 := by omega
          subst i
          simpa using ha'
  exact hloop 0 a (by omega) (cursorFamilyUpTo_zero required q a ha)

theorem appendPrimeCursors_family (required : List ℕ)
    (q : ℕ) (a : Array StrikeCursor) (ha : CursorFamilyFor required a) :
    CursorFamilyFor (required ++ [q]) (appendPrimeCursors a q) := by
  intro q' r hmem hq' h7 hr hrank
  by_cases hne : q' ≠ q
  · exact (appendPrimeCursors_family_up_to required q a ha q' r hmem
      hq' h7 hr hrank).1 hne
  · have heq : q' = q := by
      by_contra hne'
      exact hne hne'
    subst q'
    have h := appendPrimeCursors_family_up_to required q a ha q r hmem
      hq' h7 hr hrank
    exact h.2 rfl hrank

theorem empty_cursor_family : CursorFamilyFor [] #[] := by
  intro q r hmem hq h7 hr hrank
  simp at hmem

theorem fold_cursors_family_aux :
    ∀ (remaining processed : List ℕ) (a : Array StrikeCursor),
      CursorFamilyFor processed a →
      CursorFamilyFor (processed ++ remaining)
        (remaining.foldl
          (fun cursors q => if 7 < q then appendPrimeCursors cursors q else cursors) a) := by
  intro remaining
  induction remaining with
  | nil =>
      intro processed a ha
      simpa using ha
  | cons q qs ih =>
      intro processed a ha
      simp only [List.foldl]
      by_cases h7 : 7 < q
      · simp only [if_pos h7]
        have hnext := appendPrimeCursors_family processed q a ha
        have htail := ih (processed ++ [q]) (appendPrimeCursors a q) hnext
        simpa [List.append_assoc] using htail
      · simp only [if_neg h7]
        have htail := ih processed a ha
        intro q' r hmem hq' h7' hr hrank
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with hprocessed | hqmem | hqs
        · exact htail q' r (by simp [hprocessed]) hq' h7' hr hrank
        · subst q'
          exact (h7 h7').elim
        · exact htail q' r (by simp [hqs]) hq' h7' hr hrank

theorem strikeStateFor_all_cursor_family (limit : ℕ) :
    CursorFamilyFor (executableBasePrimesBelow limit)
      (strikeStateFor limit).cursors := by
  unfold strikeStateFor strikeStateFromPrimes
  have h := fold_cursors_family_aux (executableBasePrimesBelow limit) [] #[]
    empty_cursor_family
  simpa using h

theorem initial_all_cursor_family :
    CursorFamilyFor (executableBasePrimesBelow basePrimeLimit)
      (initialStrikeState ()).cursors := by
  exact strikeStateFor_all_cursor_family basePrimeLimit

theorem represented_not_dvd_small {n q : ℕ} (hn : represented n)
    (hq : Nat.Prime q) (hql : q ≤ 7) : ¬ q ∣ n := by
  have hrlt : n % wheelModulus < wheelModulus :=
    Nat.mod_lt _ (by norm_num [wheelModulus])
  have hres : residueRank (n % wheelModulus) < 48 :=
    of_decide_eq_true (by simpa [isWheelResidue] using hn.2)
  have hcop : Nat.Coprime (n % wheelModulus) wheelModulus :=
    (wheel_residue_characterization _ hrlt).mp hres
  have hq210 : q ∣ wheelModulus := by
    interval_cases q <;> norm_num at hq <;> norm_num [wheelModulus]
  have hcopq : Nat.Coprime (n % wheelModulus) q :=
    hcop.coprime_dvd_right hq210
  have hnotmod : ¬ q ∣ n % wheelModulus :=
    hq.coprime_iff_not_dvd.mp hcopq.symm
  intro hqn
  exact hnotmod ((Nat.dvd_mod_iff hq210).2 hqn)

theorem basePrime_factor_for_composite {n : ℕ}
    (hn : represented n) (hupper : n < candidateUpper + 1)
    (hnprime : ¬ Nat.Prime n) :
    ∃ q, q ∈ executableBasePrimesBelow basePrimeLimit ∧
      Nat.Prime q ∧ 7 < q ∧ q ∣ n ∧ q * q ≤ n := by
  have hnpos : 0 < n := by
    have := represented_ge_eleven_pre hn
    omega
  let q := Nat.minFac n
  have hqprime : Nat.Prime q := by
    have hn1 : n ≠ 1 := by
      have := represented_ge_eleven_pre hn
      omega
    exact Nat.minFac_prime hn1
  have hqdiv : q ∣ n := Nat.minFac_dvd n
  have hqbase : q ^ 2 ≤ n := by
    exact Nat.minFac_sq_le_self hnpos hnprime
  have hq2 : q * q ≤ n := by simpa [pow_two] using hqbase
  have hbound : n < basePrimeLimit * basePrimeLimit := by
    have hlimit : candidateUpper + 1 ≤ basePrimeLimit * basePrimeLimit := by
      norm_num [candidateUpper, candidate, basePrimeLimit]
    exact lt_of_lt_of_le hupper hlimit
  have hqlimit : q < basePrimeLimit := by
    by_contra hnot
    have hqge : basePrimeLimit ≤ q := by omega
    nlinarith
  have hqsmall : ¬ q ≤ 7 := by
    intro hqle
    exact represented_not_dvd_small hn hqprime hqle hqdiv
  have hq7 : 7 < q := by omega
  refine ⟨q, (basePrime_mem_iff).2 ⟨hqprime, hqlimit⟩, hqprime, hq7,
    hqdiv, hq2⟩

theorem array_set_preserves_family_same_key
    (required : List ℕ) (a : Array StrikeCursor) (i : ℕ)
    (x : StrikeCursor) (hi : i < a.size)
    (hkey : x.q = a[i]!.q ∧ x.residue = a[i]!.residue)
    (ha : CursorFamilyFor required a) :
    CursorFamilyFor required (a.set! i x) := by
  intro q r hreq hq h7 hr hrank
  rcases ha q r hreq hq h7 hr hrank with ⟨j, hj, hqj, hrj⟩
  have hsize : (a.set! i x).size = a.size := by simp
  by_cases hji : j = i
  · subst j
    refine ⟨i, by simpa [hsize] using hi, ?_, ?_⟩
    · rw [Array.getElem!_set!_self a i x hi]
      exact hkey.1.trans hqj
    · rw [Array.getElem!_set!_self a i x hi]
      exact hkey.2.trans hrj
  · refine ⟨j, by simpa [hsize] using hj, ?_, ?_⟩
    · rw [Array.getElem!_set!_ne a i j x (Ne.symm hji)]
      exact hqj
    · rw [Array.getElem!_set!_ne a i j x (Ne.symm hji)]
      exact hrj

theorem strikeStateStep_loop_family {lo hi : ℕ} :
    ∀ (required : List ℕ) (i : ℕ) (flags : ByteArray)
      (cursors : Array StrikeCursor),
      CursorFamilyFor required cursors →
      CursorFamilyFor required
        (strikeStateStep.loop lo hi i flags cursors).2 := by
  intro required i flags cursors hf
  induction hd : cursors.size - i using Nat.strong_induction_on
      generalizing i flags cursors with
  | h d ih =>
      unfold strikeStateStep.loop
      split
      · have hiidx : i < cursors.size := by assumption
        let stepped := strikeCursorStep flags lo hi cursors[i]!
        have hkey : stepped.2.q = cursors[i]!.q ∧
            stepped.2.residue = cursors[i]!.residue := by
          simp [stepped, strikeCursorStep]
        have hf' : CursorFamilyFor required
            (cursors.set! i stepped.2) :=
          array_set_preserves_family_same_key required cursors i stepped.2
            hiidx hkey hf
        have hrec := ih (cursors.size - (i + 1)) (by omega) (i + 1)
          stepped.1 (cursors.set! i stepped.2) hf' (by simp)
        dsimp [stepped] at hrec ⊢
        exact hrec
      · dsimp only
        exact hf

theorem strikeStateStep_family {lo hi : ℕ} (required : List ℕ)
    (state : StrikeState) (hf : CursorFamilyFor required state.cursors) :
    CursorFamilyFor required (strikeStateStep lo hi state).2.cursors := by
  have hloop := strikeStateStep_loop_family (lo := lo) (hi := hi) required 0
    (emptyFlags lo hi) state.cursors hf
  simpa [strikeStateStep] using hloop

theorem sieveSupersegment_family {lo hi : ℕ} (required : List ℕ)
    (state : StrikeState) (hf : CursorFamilyFor required state.cursors) :
    CursorFamilyFor required (sieveSupersegment lo hi state).nextState.cursors := by
  simpa [sieveSupersegment] using strikeStateStep_family required state hf

theorem localSlot_injective_represented {lo n m : ℕ}
    (hnlo : lo ≤ n) (hmlo : lo ≤ m)
    (hn : represented n) (hm : represented m)
    (hslot : localSlot lo n = localSlot lo m) : n = m := by
  have hn8 : 8 ≤ n := by
    have h := represented_ge_eleven_pre hn
    omega
  have hm8 : 8 ≤ m := by
    have h := represented_ge_eleven_pre hm
    omega
  have hfirstn : firstWheelAtOrAfter (max lo 8) ≤ n :=
    firstWheel_le_of_represented (max_le hnlo hn8) hn
  have hfirstm : firstWheelAtOrAfter (max lo 8) ≤ m :=
    firstWheel_le_of_represented (max_le hmlo hm8) hm
  have hfirstrep : represented (firstWheelAtOrAfter (max lo 8)) :=
    firstWheel_represented (max lo 8) (by omega)
  have hgn := globalSlot_mono_represented hfirstn hfirstrep hn
  have hgm := globalSlot_mono_represented hfirstm hfirstrep hm
  unfold localSlot firstSlotAtOrAfter at hslot
  have hglobal : globalSlot n = globalSlot m := by omega
  exact globalSlot_injective_represented hn hm hglobal

theorem markProgression_index_bound {lo hi : ℕ}
    (hlohi : lo ≤ hi) {cursor : StrikeCursor}
    (hc : WheelCursorValid lo cursor) :
    ∀ k, k < strikeCount cursor.next hi (wheelModulus * cursor.q) →
      localSlot lo (cursor.next + k * (wheelModulus * cursor.q)) <
        slotCount lo hi := by
  rcases hc.1 with ⟨hq, h7, hr, hq2, hnext, hprog, hleast⟩
  intro k hk
  have hperiod : 0 < wheelModulus * cursor.q := by
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  have hnhi : cursor.next + k * (wheelModulus * cursor.q) < hi :=
    strikeCount_below cursor.next hi (wheelModulus * cursor.q) hperiod hk
  have hnprog : cursorProgression cursor.q cursor.residue
      (cursor.next + k * (wheelModulus * cursor.q)) :=
    cursorProgression_iter hprog
  have hnrep : represented (cursor.next + k * (wheelModulus * cursor.q)) := by
    apply progression_represented hq h7 hr hc.2 hnprog
    · exact le_trans hq2 (by omega)
    · exact le_trans hnext (by omega)
    · exact hnhi
  exact localSlot_lt_slotCount_of_represented
    (le_trans hnext (by omega)) hnhi hnrep

theorem markProgression_clears_from
    {lo hi target : ℕ} (hlohi : lo ≤ hi)
    {cursor : StrikeCursor} (hc : WheelCursorValid lo cursor)
    (htarget : represented target) (htlo : lo ≤ target) (hthi : target < hi)
    (hdiv : cursor.q ∣ target) (hbase : cursor.q * cursor.q ≤ target)
    (hres : target % wheelModulus = cursor.residue % wheelModulus)
    {flags : ByteArray} (hflagsize : flags.size = slotCount lo hi) :
    flagValue (markProgression flags lo hi cursor.q cursor.next)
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
        (wheelModulus * cursor.q) ≤ k * (wheelModulus * cursor.q) :=
      Nat.mul_le_mul_right _ hkge
    have hfinish := strikeCount_ge cursor.next hi (wheelModulus * cursor.q) hperiod
    have hupper : cursor.next + k * (wheelModulus * cursor.q) < hi := by
      simpa [heq] using hthi
    omega
  have hidx : ∀ j, j < count →
      localSlot lo (cursor.next + j * (wheelModulus * cursor.q)) < flags.size := by
    intro j hj
    have hslot := markProgression_index_bound hlohi hc j (by simpa [count] using hj)
    rw [hflagsize]
    exact hslot
  have htidx : localSlot lo target < flags.size := by
    rw [hflagsize]
    exact localSlot_lt_slotCount_of_represented htlo hthi htarget
  have hzero := markProgression_loop_zero lo hi cursor.q cursor.next
    (localSlot lo target) count htidx hidx ⟨k, hklt, ?_⟩
  · simpa [markProgression, count, wheelModulus] using hzero
  · rw [heq]
    simp [wheelModulus]

theorem markProgression_preserves_from
    {lo hi target : ℕ} (hlohi : lo ≤ hi)
    {cursor : StrikeCursor} (hc : WheelCursorValid lo cursor)
    (htarget : represented target) (htlo : lo ≤ target) (hthi : target < hi)
    (hnohit : ¬ (cursor.q ∣ target ∧ cursor.q * cursor.q ≤ target))
    {flags : ByteArray} {value : UInt8}
    (hvalue : flagValue flags (localSlot lo target) = value)
    (hflagsize : flags.size = slotCount lo hi) :
    flagValue (markProgression flags lo hi cursor.q cursor.next)
      (localSlot lo target) = value := by
  rcases hc.1 with ⟨hq, h7, hr, hq2next, hnext, hprog, hleast⟩
  have hperiod : 0 < wheelModulus * cursor.q := by
    have hqpos := hq.pos
    norm_num [wheelModulus]
    omega
  let count := strikeCount cursor.next hi (wheelModulus * cursor.q)
  have hidx : ∀ j, j < count →
      localSlot lo (cursor.next + j * (wheelModulus * cursor.q)) < flags.size := by
    intro j hj
    have hslot := markProgression_index_bound hlohi hc j (by simpa [count] using hj)
    rw [hflagsize]
    exact hslot
  have htidx : localSlot lo target < flags.size := by
    rw [hflagsize]
    exact localSlot_lt_slotCount_of_represented htlo hthi htarget
  have hne : ∀ j, j < count →
      localSlot lo (cursor.next + j * (wheelModulus * cursor.q)) ≠
        localSlot lo target := by
    intro j hj hslot
    have hnhi : cursor.next + j * (wheelModulus * cursor.q) < hi :=
      strikeCount_below cursor.next hi (wheelModulus * cursor.q) hperiod
        (by simpa [count] using hj)
    have hnprog : cursorProgression cursor.q cursor.residue
        (cursor.next + j * (wheelModulus * cursor.q)) :=
      cursorProgression_iter hprog
    have hnrep : represented (cursor.next + j * (wheelModulus * cursor.q)) := by
      apply progression_represented hq h7 hr hc.2 hnprog
      · exact le_trans hq2next (by omega)
      · exact le_trans hnext (by omega)
      · exact hnhi
    have heq := localSlot_injective_represented
      (lo := lo) htlo (le_trans hnext (by omega)) htarget hnrep hslot.symm
    apply hnohit
    constructor
    · simpa [heq] using hnprog.1
    · omega
  have hloop := markProgression_loop_preserves_of_no_hit lo
    (wheelModulus * cursor.q) flags cursor.next count (localSlot lo target)
    htidx hidx hne
  simpa [markProgression, count, wheelModulus] using hloop.trans hvalue

theorem strikeStateStep_loop_preserves_zero
    {lo hi target : ℕ} :
    ∀ (i : ℕ) (flags : ByteArray) (cursors : Array StrikeCursor),
      target < flags.size → flagValue flags target = 0 →
      flagValue (strikeStateStep.loop lo hi i flags cursors).1 target = 0 := by
  intro i flags cursors htarget hzero'
  induction hd : cursors.size - i using Nat.strong_induction_on
      generalizing i flags cursors with
  | h d ih =>
      unfold strikeStateStep.loop
      split
      · have hiidx : i < cursors.size := by assumption
        let stepped := strikeCursorStep flags lo hi cursors[i]!
        have hzeroStep : flagValue stepped.1 target = 0 := by
          have hsize : stepped.1.size = flags.size := by
            dsimp [stepped, strikeCursorStep]
            exact markProgression_size flags lo hi _ _
          have htarget' : target < stepped.1.size := by
            simpa [hsize] using htarget
          have hloop := markProgression_loop_zero_of_zero lo
            (210 * cursors[i]!.q)
            flags
            (firstAtLeast cursors[i]!.next (210 * cursors[i]!.q) lo)
            (strikeCount
              (firstAtLeast cursors[i]!.next (210 * cursors[i]!.q) lo)
              hi (210 * cursors[i]!.q)) target htarget hzero'
          simpa [stepped, strikeCursorStep, markProgression] using hloop
        have hsize : stepped.1.size = flags.size := by
          dsimp [stepped, strikeCursorStep]
          exact markProgression_size flags lo hi _ _
        have hrec := ih (cursors.size - (i + 1)) (by omega) (i + 1)
          stepped.1 (cursors.set! i stepped.2)
          (by simpa [hsize] using htarget) hzeroStep (by simp)
        dsimp [stepped] at hrec ⊢
        exact hrec
      · exact hzero'

theorem strikeStateStep_loop_clears_at
    {lo hi target q r j : ℕ} (hlohi : lo ≤ hi)
    (htarget : represented target) (htlo : lo ≤ target) (hthi : target < hi)
    (hdiv : q ∣ target) (hbase : q * q ≤ target)
    (hres : target % wheelModulus = r % wheelModulus)
    (hj : j < cursors.size)
    (hkey : cursors[j]!.q = q ∧ cursors[j]!.residue = r)
    (hmixed : MixedWheelCursorValid lo hi i cursors)
    (hflagsize : flags.size = slotCount lo hi)
    (htargetidx : localSlot lo target < flags.size) :
    i ≤ j → flagValue flags (localSlot lo target) = 0 ∨
      flagValue flags (localSlot lo target) = 1 →
      flagValue (strikeStateStep.loop lo hi i flags cursors).1
        (localSlot lo target) = 0 := by
  intro hile hbinary
  revert hj hkey hmixed hflagsize htargetidx hile hbinary
  induction hd : cursors.size - i using Nat.strong_induction_on
      generalizing i flags cursors with
  | h d ih =>
      intro hj hkey hmixed hflagsize htargetidx hile hbinary
      unfold strikeStateStep.loop
      split
      · have hiidx : i < cursors.size := by assumption
        by_cases hij : i = j
        · subst j
          have hcur : WheelCursorValid lo cursors[i]! :=
            (hmixed i hiidx).2 (by omega)
          let stepped := strikeCursorStep flags lo hi cursors[i]!
          have hzero : flagValue stepped.1 (localSlot lo target) = 0 := by
            have hdiv' : cursors[i]!.q ∣ target := by
              simpa [hkey.1] using hdiv
            have hbase' : cursors[i]!.q * cursors[i]!.q ≤ target := by
              simpa [hkey.1] using hbase
            have hres' : target % wheelModulus =
                cursors[i]!.residue % wheelModulus := by
              simpa [hkey.2] using hres
            have hcleared := markProgression_clears_from hlohi hcur htarget
              htlo hthi hdiv' hbase' hres' hflagsize
            have hstart : firstAtLeast cursors[i]!.next
                (210 * cursors[i]!.q) lo = cursors[i]!.next := by
              exact firstAtLeast_eq_of_ge _ _ _ hcur.1.2.2.2.2.1
            have hstepdef : stepped.1 = markProgression flags lo hi
                cursors[i]!.q cursors[i]!.next := by
              simp [stepped, strikeCursorStep, hstart]
            rw [hstepdef]
            exact hcleared
          have hsize : stepped.1.size = flags.size := by
            dsimp [stepped, strikeCursorStep]
            exact markProgression_size flags lo hi _ _
          have htail := strikeStateStep_loop_preserves_zero
            (lo := lo) (hi := hi) (target := localSlot lo target)
            (i := i + 1) (flags := stepped.1)
            (cursors := cursors.set! i stepped.2)
            (by simpa [hsize] using htargetidx) hzero
          dsimp [stepped] at htail ⊢
          exact htail
        · have hilti : i < j := by omega
          have hcur : WheelCursorValid lo cursors[i]! :=
            (hmixed i hiidx).2 (by omega)
          let stepped := strikeCursorStep flags lo hi cursors[i]!
          have hidx : ∀ k, k < strikeCount cursors[i]!.next hi
              (wheelModulus * cursors[i]!.q) →
              localSlot lo (cursors[i]!.next +
                k * (wheelModulus * cursors[i]!.q)) < flags.size := by
            intro k hk
            have hslot := markProgression_index_bound hlohi hcur k hk
            exact lt_of_lt_of_eq hslot hflagsize.symm
          have hbinary' : flagValue stepped.1 (localSlot lo target) = 0 ∨
              flagValue stepped.1 (localSlot lo target) = 1 := by
            have hstart : firstAtLeast cursors[i]!.next
                (210 * cursors[i]!.q) lo = cursors[i]!.next := by
              exact firstAtLeast_eq_of_ge _ _ _ hcur.1.2.2.2.2.1
            have hloop := markProgression_loop_zero_or_one lo
              (wheelModulus * cursors[i]!.q) flags cursors[i]!.next
              (strikeCount cursors[i]!.next hi
                (wheelModulus * cursors[i]!.q)) (localSlot lo target)
              htargetidx hbinary hidx
            simpa [stepped, strikeCursorStep, hstart, markProgression,
              wheelModulus] using hloop
          have hstep : WheelCursorValid hi stepped.2 :=
            strikeCursorStep_wheel_valid hlohi hcur
          have hmixed' : MixedWheelCursorValid lo hi (i + 1)
              (cursors.set! i stepped.2) :=
            array_set_mixed_valid cursors stepped.2 hstep hmixed hiidx
          have hkey' : (cursors.set! i stepped.2)[j]!.q = q ∧
              (cursors.set! i stepped.2)[j]!.residue = r := by
            constructor
            · rw [Array.getElem!_set!_ne cursors i j stepped.2 hij]
              exact hkey.1
            · rw [Array.getElem!_set!_ne cursors i j stepped.2 hij]
              exact hkey.2
          have hsize : stepped.1.size = flags.size := by
            dsimp [stepped, strikeCursorStep]
            exact markProgression_size flags lo hi _ _
          have hj' : j < (cursors.set! i stepped.2).size := by
            simpa using hj
          have hrec := ih (cursors.size - (i + 1)) (by omega)
            (cursors := cursors.set! i stepped.2) (i := i + 1)
            (flags := stepped.1) (by simp) hj' hkey' hmixed'
            (by simpa [hsize] using hflagsize)
            (by simpa [hsize] using htargetidx) (by omega) hbinary'
          dsimp [stepped] at hrec ⊢
          exact hrec
      · have : False := by omega
        exact this.elim

theorem strikeStateStep_loop_prime
    {lo hi target : ℕ} (hlohi : lo ≤ hi)
    (htarget : represented target) (hprime : Nat.Prime target)
    (htlo : lo ≤ target) (hthi : target < hi) {value : UInt8} :
    ∀ (i : ℕ) (flags : ByteArray) (cursors : Array StrikeCursor),
      MixedWheelCursorValid lo hi i cursors →
      flags.size = slotCount lo hi →
      localSlot lo target < flags.size →
      flagValue flags (localSlot lo target) = value →
      flagValue (strikeStateStep.loop lo hi i flags cursors).1
        (localSlot lo target) = value := by
  intro i flags cursors hm hflagsize htargetidx hvalue
  induction hd : cursors.size - i using Nat.strong_induction_on
      generalizing i flags cursors with
  | h d ih =>
      unfold strikeStateStep.loop
      split
      · have hiidx : i < cursors.size := by assumption
        have hcur : WheelCursorValid lo cursors[i]! :=
          (hm i hiidx).2 (by omega)
        have hnohit : ¬ (cursors[i]!.q ∣ target ∧
            cursors[i]!.q * cursors[i]!.q ≤ target) := by
          intro hbad
          rcases hbad with ⟨hdiv, hbase⟩
          have hq2 : 2 ≤ cursors[i]!.q := hcur.1.1.two_le
          have hqeq : cursors[i]!.q = target :=
            (Nat.dvd_prime_two_le hprime hq2).mp hdiv
          subst target
          nlinarith
        let stepped := strikeCursorStep flags lo hi cursors[i]!
        have hvalue' := markProgression_preserves_from
          (lo := lo) (hi := hi) (target := target) hlohi hcur htarget
          htlo hthi hnohit (flags := flags) hvalue hflagsize
        have hstart : firstAtLeast cursors[i]!.next
            (210 * cursors[i]!.q) lo = cursors[i]!.next := by
          exact firstAtLeast_eq_of_ge _ _ _ hcur.1.2.2.2.2.1
        have hvalueStep : flagValue stepped.1 (localSlot lo target) = value := by
          simpa [stepped, strikeCursorStep, hstart, wheelModulus] using hvalue'
        have hsize : stepped.1.size = flags.size := by
          dsimp [stepped, strikeCursorStep]
          exact markProgression_size flags lo hi _ _
        have hstep : WheelCursorValid hi stepped.2 :=
          strikeCursorStep_wheel_valid hlohi hcur
        have hm' : MixedWheelCursorValid lo hi (i + 1)
            (cursors.set! i stepped.2) :=
          array_set_mixed_valid cursors stepped.2 hstep hm hiidx
        have hrec := ih (cursors.size - (i + 1)) (by omega) (i + 1)
          stepped.1 (cursors.set! i stepped.2) hm'
          (by simpa [hsize] using hflagsize)
          (by simpa [hsize] using htargetidx)
          hvalueStep (by simp)
        dsimp [stepped] at hrec ⊢
        exact hrec
      · dsimp only
        exact hvalue

theorem sieveSupersegment_prime_flags
    {lo hi : ℕ} (hlohi : lo ≤ hi)
    (htarget : represented target) (hprime : Nat.Prime target)
    (htlo : lo ≤ target) (hthi : target < hi)
    (hstate : MixedWheelCursorValid lo hi 0 state.cursors)
    {value : UInt8} (hvalue : flagValue (emptyFlags lo hi)
      (localSlot lo target) = value) :
    flagValue (sieveSupersegment lo hi state).flags
      (localSlot lo target) = value := by
  have hsize : (emptyFlags lo hi).size = slotCount lo hi := by
    change (Array.replicate (slotCount lo hi) 1).size = slotCount lo hi
    simp
  have hidx : localSlot lo target < (emptyFlags lo hi).size := by
    rw [hsize]
    exact localSlot_lt_slotCount_of_represented htlo hthi htarget
  have hloop := strikeStateStep_loop_prime hlohi htarget hprime htlo hthi
    0 (emptyFlags lo hi) state.cursors hstate hsize hidx hvalue
  simpa [sieveSupersegment, strikeStateStep] using hloop

theorem all_wheel_valid_to_mixed {lo hi : ℕ} {a : Array StrikeCursor}
    (h : AllWheelCursorValid lo a) :
    MixedWheelCursorValid lo hi 0 a := by
  intro j hj
  exact ⟨fun hlt => by omega, fun _ => h j hj⟩

theorem sieveSupersegment_flags_correct {lo hi : ℕ}
    (hlohi : lo ≤ hi) (hupper : hi ≤ candidateUpper + 1)
    (state : StrikeState) (hstate : AllWheelCursorValid lo state.cursors)
    (hfamily : CursorFamilyFor (executableBasePrimesBelow basePrimeLimit)
      state.cursors) :
    PrimeFlagsCorrect lo hi (sieveSupersegment lo hi state).flags := by
  intro n hnlo hnhi hnrep
  by_cases hprime : Nat.Prime n
  · have hidx : localSlot lo n < slotCount lo hi :=
      localSlot_lt_slotCount_of_represented hnlo hnhi hnrep
    have hempty : flagValue (emptyFlags lo hi) (localSlot lo n) = 1 := by
      exact emptyFlags_get hidx
    have hmixed : MixedWheelCursorValid lo hi 0 state.cursors :=
      all_wheel_valid_to_mixed hstate
    have hvalue := sieveSupersegment_prime_flags hlohi hnrep hprime hnlo hnhi
      hmixed hempty
    simpa [flaggedPrime, hnrep.2, hvalue, hprime]
  · have hidx : localSlot lo n < slotCount lo hi :=
      localSlot_lt_slotCount_of_represented hnlo hnhi hnrep
    obtain ⟨q, hqmem, hq, hq7, hqdiv, hqbase⟩ :=
      basePrime_factor_for_composite hnrep (by omega) hprime
    have hrlt : n % wheelModulus < wheelModulus :=
      Nat.mod_lt _ (by norm_num [wheelModulus])
    have hrrank : residueRank (n % wheelModulus) < 48 :=
      of_decide_eq_true (by simpa [isWheelResidue] using hnrep.2)
    obtain ⟨j, hj, hqj, hrj⟩ :=
      hfamily q (n % wheelModulus) hqmem hq hq7 hrlt hrrank
    have hflagsize : (emptyFlags lo hi).size = slotCount lo hi := by
      change (Array.replicate (slotCount lo hi) 1).size = slotCount lo hi
      simp
    have hmixed : MixedWheelCursorValid lo hi 0 state.cursors :=
      all_wheel_valid_to_mixed hstate
    have hloop := strikeStateStep_loop_clears_at
      (lo := lo) (hi := hi) (target := n) (q := q)
      (r := n % wheelModulus) (j := j) (i := 0)
      (flags := emptyFlags lo hi) hlohi hnrep hnlo hnhi hqdiv hqbase
      (by simpa [hrj]) hj ⟨hqj, hrj⟩ hmixed hflagsize
      (by simpa [hflagsize] using hidx) (by omega)
      (Or.inr (emptyFlags_get hidx))
    have hvalue : flagValue (sieveSupersegment lo hi state).flags
        (localSlot lo n) = 0 := by
      simpa [sieveSupersegment, strikeStateStep] using hloop
    simpa [flaggedPrime, hnrep.2, hvalue, hprime]

theorem sieveSupersegment_wheel_valid {lo hi : ℕ}
    (hlohi : lo ≤ hi) (state : StrikeState)
    (hstate : AllWheelCursorValid lo state.cursors) :
    AllWheelCursorValid hi (sieveSupersegment lo hi state).nextState.cursors := by
  have hmixed := strikeStateStep_loop_mixed hlohi 0 (emptyFlags lo hi)
    state.cursors (all_wheel_valid_to_mixed hstate)
  have hsize :
      (strikeStateStep.loop lo hi 0 (emptyFlags lo hi) state.cursors).2.size =
        state.cursors.size := by
    exact strikeStateStep_loop_cursor_size lo hi 0 (emptyFlags lo hi) state.cursors
  intro j hj
  have hj' : j < state.cursors.size := by
    simpa [sieveSupersegment, strikeStateStep, hsize] using hj
  have hfinal := hmixed j (by simpa [sieveSupersegment, strikeStateStep] using hj)
  exact hfinal.1 (by simpa [hsize] using hj')

theorem strikeStateFor_all_wheel_valid (limit : ℕ) :
    AllWheelCursorValid prefixLower (strikeStateFor limit).cursors := by
  unfold strikeStateFor strikeStateFromPrimes
  exact fold_cursors_wheel_valid_aux limit
    (executableBasePrimesBelow limit) #[]
    (by intro i hi; simp at hi)
    (by intro q hq; exact basePrime_mem_iff.mp hq)

theorem initial_all_wheel_valid :
    AllWheelCursorValid prefixLower (initialStrikeState ()).cursors := by
  exact strikeStateFor_all_wheel_valid basePrimeLimit

theorem initial_all_cursor_valid :
    AllCursorValid prefixLower (initialStrikeState ()).cursors := by
  intro i hi
  exact (initial_all_wheel_valid i hi).1

end Gap6
