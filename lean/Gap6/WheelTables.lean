import Gap6.PairSieve
import Mathlib.Tactic.IntervalCases

namespace Gap6

/-! Small, source-preserving facts about the executable 48-entry wheel table.

    The search proofs below are structural proofs over the bounded recursion in
    `PairSieve`; they do not expand a 210 by 210 finite table.  This module is
    deliberately kept independent of the legacy sieve certificate. -/

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem wheelResidue_lt (i : Fin 48) :
    wheelResidues[i.1]! < wheelModulus := by
  fin_cases i <;> decide

theorem wheelResidue_rank_lt (i : Fin 48) :
    residueRank wheelResidues[i.1]! < 48 := by
  fin_cases i <;> decide

theorem wheelResidue_pos (i : Fin 48) : 0 < wheelResidues[i.1]! := by
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
theorem residueRank_wheel_fin : ∀ i : Fin 48,
    residueRank wheelResidues[i.1]! = i.1 := by
  decide

set_option maxRecDepth 100000 in
theorem wheelResidues_strictMono_fin : ∀ i j : Fin 48,
    i.1 < j.1 → wheelResidues[i.1]! < wheelResidues[j.1]! := by
  decide

theorem residueRank_mem_index {r : ℕ} (hr : r < wheelModulus)
    (hres : residueRank r < 48) :
    ∃ i : Fin 48, wheelResidues[i.1]! = r ∧ residueRank r = i.1 := by
  have hmem : r ∈ (wheelResidues.toList : List ℕ) :=
    (wheelResidues_rank_spec r hr).mp hres
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  have hi48 : i.1 < 48 := by simpa [wheelResidues_length] using i.2
  let j : Fin 48 := ⟨i.1, hi48⟩
  have hbang : wheelResidues[i.1]! = wheelResidues[i.1] := by
    calc
      wheelResidues[i.1]! = wheelResidues.getD i.1 default :=
        Array.getElem!_eq_getD
      _ = wheelResidues[i.1] :=
        (Array.getElem_eq_getD (h := i.2) default).symm
  have hget : wheelResidues.toList.get i = wheelResidues[i.1]! := by
    rw [List.get_eq_getElem]
    exact (Array.getElem_toList i.2).trans hbang.symm
  have hiarr : wheelResidues[i.1]! = r := hget.symm.trans hi
  refine ⟨j, hiarr, ?_⟩
  have hj := residueRank_wheel_fin j
  have hji : wheelResidues[j.1]! = wheelResidues[i.1]! := by rfl
  have hj' : residueRank (wheelResidues[i.1]!) = i.1 := by
    rw [← hji]
    exact hj
  rw [hiarr] at hj'
  exact hj'

theorem residueRank_mono {a b : ℕ} (ha : a < wheelModulus) (hb : b < wheelModulus)
    (hares : residueRank a < 48) (hbres : residueRank b < 48) (hab : a ≤ b) :
    residueRank a ≤ residueRank b := by
  obtain ⟨ia, haeq, hia⟩ := residueRank_mem_index ha hares
  obtain ⟨ib, hbeq, hib⟩ := residueRank_mem_index hb hbres
  by_contra hnot
  have hji : ib.1 < ia.1 := by omega
  have hlt := wheelResidues_strictMono_fin ib ia hji
  omega

theorem firstWheel_seek_ge (q r i : ℕ) (hr : r < wheelModulus)
    (hi : i ≤ 48) :
    r + wheelModulus * q ≤ firstWheelAtOrAfter.seek q r i := by
  induction h : 48 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
      unfold firstWheelAtOrAfter.seek
      dsimp
      split
      · split
        · have hcomm : wheelModulus * q = q * wheelModulus := Nat.mul_comm _ _
          omega
        · exact ih (48 - (i + 1)) (by omega) (i + 1) (by omega) (by omega)
      · have hfirst : wheelResidues[0]! = 1 := by decide
        norm_num [wheelModulus, hfirst] at hr ⊢
        omega

theorem firstWheel_seek_is_wheel (q r i : ℕ) (hr : r < wheelModulus)
    (hi : i ≤ 48) :
    isWheelResidue ((firstWheelAtOrAfter.seek q r i) % wheelModulus) = true := by
  induction h : 48 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
      unfold firstWheelAtOrAfter.seek
      dsimp
      split
      · split
        · have hi' : i < 48 := by omega
          have hri := wheelResidue_rank_lt (⟨i, hi'⟩ : Fin 48)
          have hmod := wheelResidue_lt (⟨i, hi'⟩ : Fin 48)
          simp [isWheelResidue, Nat.add_mod, Nat.mul_mod,
            Nat.mod_eq_of_lt hmod, hri]
        · exact ih (48 - (i + 1)) (by omega) (i + 1) (by omega) (by omega)
      · have hfirst : wheelResidues[0]! = 1 := by decide
        have hmod : wheelResidues[0]! < wheelModulus :=
          wheelResidue_lt (⟨0, by omega⟩ : Fin 48)
        have hrank : residueRank wheelResidues[0]! < 48 :=
          wheelResidue_rank_lt (⟨0, by omega⟩ : Fin 48)
        norm_num [wheelModulus, isWheelResidue, residueRank, hfirst]

theorem firstWheel_seek_le_target (q r j i : ℕ) (hr : r < wheelModulus)
    (hri : r ≤ wheelResidues[j]!) (hi : i ≤ j) (hj : j < 48) :
    firstWheelAtOrAfter.seek q r i ≤
      q * wheelModulus + wheelResidues[j]! := by
  induction d : j - i using Nat.strong_induction_on generalizing i j with
  | h d ih =>
      unfold firstWheelAtOrAfter.seek
      dsimp
      have hi48 : i < 48 := by omega
      by_cases hbranch : r ≤ wheelResidues[i]!
      · simp [hi48, hbranch]
        have hcurrent : wheelResidues[i]! ≤ wheelResidues[j]! := by
          by_cases hieq : i = j
          · subst j
            exact le_rfl
          · have hij : i < j := by omega
            have hmono := wheelResidues_strictMono_fin
              (⟨i, hi48⟩ : Fin 48) (⟨j, hj⟩ : Fin 48) hij
            simpa using (Nat.le_of_lt hmono)
        omega
      · simp [hi48, hbranch]
        have hne : i ≠ j := by
          intro hij
          subst j
          exact hbranch hri
        have hij : i < j := by omega
        exact ih (j - (i + 1)) (by omega) j (i + 1) hri (by omega) hj (by omega)

theorem firstWheel_seek_le_index (q j i : ℕ) (hi : i ≤ j) (hj : j < 48) :
    firstWheelAtOrAfter.seek q wheelResidues[j]! i ≤
      q * wheelModulus + wheelResidues[j]! := by
  exact firstWheel_seek_le_target q wheelResidues[j]! j i
    (wheelResidue_lt ⟨j, hj⟩) le_rfl hi hj

theorem firstWheel_seek_le_fallback (q r i : ℕ) (hr : r < wheelModulus)
    (hi : i ≤ 48) :
    firstWheelAtOrAfter.seek q r i ≤
      (q + 1) * wheelModulus + wheelResidues[0]! := by
  induction h : 48 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
      unfold firstWheelAtOrAfter.seek
      dsimp
      by_cases hi48 : i < 48
      · by_cases hbranch : r ≤ wheelResidues[i]!
        · rw [if_pos hi48, if_pos hbranch]
          have hrr : wheelResidues[i]! < wheelModulus := by
            have h := wheelResidue_lt (⟨i, hi48⟩ : Fin 48)
            simpa using h
          have hfirst : wheelResidues[0]! = 1 := by decide
          have hrr' : wheelResidues[i]! < 210 := by
            simpa [wheelModulus] using hrr
          norm_num [wheelModulus, hfirst] at ⊢
          omega
        · rw [if_pos hi48, if_neg hbranch]
          exact ih (48 - (i + 1)) (by omega) (i + 1) (by omega) (by omega)
      · rw [if_neg hi48]

theorem lastWheel_seek_ge_target (q r j i : ℕ) (hr : r < wheelModulus)
    (hjr : wheelResidues[j]! ≤ r) (hj : j < 48) (hij : i + j ≤ 47) :
    q * wheelModulus + wheelResidues[j]! ≤
      lastWheelBefore.seek q r i := by
  induction d : 47 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
      unfold lastWheelBefore.seek
      dsimp
      by_cases hi48 : i < 48
      · have hklt : 47 - i < 48 := by omega
        by_cases hbranch : wheelResidues[47 - i]! ≤ r
        · rw [if_pos hi48, if_pos hbranch]
          have hjk : j ≤ 47 - i := by omega
          have hcurrent : wheelResidues[j]! ≤ wheelResidues[47 - i]! := by
            by_cases heq : j = 47 - i
            · simpa [heq]
            · have hjlt : j < 47 - i := by omega
              have hmono := wheelResidues_strictMono_fin
                (⟨j, hj⟩ : Fin 48) (⟨47 - i, hklt⟩ : Fin 48) hjlt
              have hmono' : wheelResidues[j]! < wheelResidues[47 - i]! := by
                simpa using hmono
              exact Nat.le_of_lt hmono'
          omega
        · rw [if_pos hi48, if_neg hbranch]
          have hsum_lt : i + j < 47 := by
            by_contra hnot
            have hsum : i + j = 47 := by omega
            have heq : j = 47 - i := by omega
            apply hbranch
            rw [← heq]
            exact hjr
          have hnext : (i + 1) + j ≤ 47 := by omega
          exact ih (47 - (i + 1)) (by omega) (i + 1) hnext (by omega)
      · have : False := by omega
        exact this.elim

theorem lastWheel_seek_ge_previous (q r i : ℕ) (hi : i ≤ 48) (hq : 0 < q) :
    (q - 1) * wheelModulus + wheelResidues[47]! ≤
      lastWheelBefore.seek q r i := by
  induction h : 48 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
      unfold lastWheelBefore.seek
      dsimp
      by_cases hi48 : i < 48
      · by_cases hbranch : wheelResidues[47 - i]! ≤ r
        · rw [if_pos hi48, if_pos hbranch]
          have hpos : 0 < wheelResidues[47 - i]! :=
            wheelResidue_pos ⟨47 - i, by omega⟩
          have hlast : wheelResidues[47]! = 209 := by decide
          norm_num [wheelModulus, hlast] at ⊢
          omega
        · rw [if_pos hi48, if_neg hbranch]
          exact ih (48 - (i + 1)) (by omega) (i + 1) (by omega) (by omega)
      · rw [if_neg hi48, if_neg (Nat.ne_of_gt hq)]

theorem lastWheel_seek_is_wheel_or_zero (q r i : ℕ) (hi : i ≤ 48) :
    lastWheelBefore.seek q r i = 0 ∨
      isWheelResidue ((lastWheelBefore.seek q r i) % wheelModulus) = true := by
  induction h : 48 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
      unfold lastWheelBefore.seek
      dsimp
      by_cases hi48 : i < 48
      · by_cases hbranch : wheelResidues[47 - i]! ≤ r
        · right
          rw [if_pos hi48, if_pos hbranch]
          have hlt : wheelResidues[47 - i]! < wheelModulus :=
            wheelResidue_lt ⟨47 - i, by omega⟩
          have hrank : residueRank wheelResidues[47 - i]! < 48 :=
            wheelResidue_rank_lt ⟨47 - i, by omega⟩
          simp [isWheelResidue, Nat.add_mod, Nat.mul_mod,
            Nat.mod_eq_of_lt hlt, hrank]
        · simpa [hi48, hbranch] using
            ih (48 - (i + 1)) (by omega) (i + 1) (by omega)
      · by_cases hq : q = 0
        · left
          rw [if_neg hi48, if_pos hq]
        · right
          have hlt : wheelResidues[47]! < wheelModulus := wheelResidue_lt ⟨47, by omega⟩
          have hrank : residueRank wheelResidues[47]! < 48 :=
            wheelResidue_rank_lt ⟨47, by omega⟩
          simp [hi48, hq, isWheelResidue, Nat.add_mod, Nat.mul_mod,
            Nat.mod_eq_of_lt hlt, hrank]

end Gap6
