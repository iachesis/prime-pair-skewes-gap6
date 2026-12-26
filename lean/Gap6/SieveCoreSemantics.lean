import Gap6.WheelTables
import Gap6.SlotRegression

namespace Gap6

/-! Lightweight ordinary semantics for the wheel index and sieve cursor base.

    The finite table/search material is in `WheelTables`; this file contains
    only the arithmetic bridge used by the cursor proofs.  It does not import
    the legacy prefix certificate or its generated trace. -/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

theorem firstWheel_ge (n : ℕ) (hn : 8 ≤ n) :
    n ≤ firstWheelAtOrAfter n := by
  unfold firstWheelAtOrAfter
  generalize hq : n / wheelModulus = q
  generalize hr : n % wheelModulus = r
  have hrlt : r < wheelModulus := by
    rw [← hr]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hseek := firstWheel_seek_ge q r 0 hrlt (by norm_num)
  rw [show n = r + wheelModulus * q by
    rw [← hr, ← hq]
    exact (Nat.mod_add_div n wheelModulus).symm]
  exact hseek

theorem firstWheel_represented (n : ℕ) (hn : 8 ≤ n) :
    represented (firstWheelAtOrAfter n) := by
  have hge := firstWheel_ge n hn
  constructor
  · omega
  · change isWheelResidue
      ((firstWheelAtOrAfter.seek (n / wheelModulus) (n % wheelModulus) 0) %
        wheelModulus) = true
    exact firstWheel_seek_is_wheel _ _ _
      (Nat.mod_lt _ (by norm_num [wheelModulus])) (by norm_num)

theorem represented_ge_eleven_pre {n : ℕ} (hn : represented n) : 11 ≤ n := by
  rcases hn with ⟨hn8, hnres⟩
  generalize hq : n / wheelModulus = q
  generalize hr : n % wheelModulus = r
  have hrlt : r < wheelModulus := by
    rw [← hr]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hnrepr : n = r + wheelModulus * q := by
    rw [← hr, ← hq]
    exact (Nat.mod_add_div n wheelModulus).symm
  have hnres' := hnres
  rw [hr] at hnres'
  have hres : residueRank r < 48 :=
    of_decide_eq_true (by simpa [isWheelResidue] using hnres')
  have hmem : r ∈ (wheelResidues.toList : List ℕ) :=
    (wheelResidues_rank_spec r hrlt).mp hres
  simp [wheelResidues] at hmem
  by_cases hq0 : q = 0
  · rw [hq0] at hnrepr
    omega
  · have hq1 : 1 ≤ q := by omega
    rw [hnrepr]
    norm_num [wheelModulus]
    omega

theorem firstWheel_eq_of_represented {n : ℕ} (hn : represented n) :
    firstWheelAtOrAfter n = n := by
  have hn8 : 8 ≤ n := by
    have h := represented_ge_eleven_pre hn
    omega
  rcases hn with ⟨_, hnres⟩
  generalize hq : n / wheelModulus = q
  generalize hr : n % wheelModulus = r
  have hrlt : r < wheelModulus := by
    rw [← hr]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hnrepr : n = r + wheelModulus * q := by
    rw [← hr, ← hq]
    exact (Nat.mod_add_div n wheelModulus).symm
  have hnres' := hnres
  rw [hr] at hnres'
  have hres : residueRank r < 48 :=
    of_decide_eq_true (by simpa [isWheelResidue] using hnres')
  obtain ⟨j, hjr, _⟩ := residueRank_mem_index hrlt hres
  have hseek := firstWheel_seek_le_target q r j 0 hrlt
    (by rw [hjr]) (by omega) (by omega)
  have hle : firstWheelAtOrAfter n ≤ n := by
    unfold firstWheelAtOrAfter
    rw [hq, hr]
    rw [hjr] at hseek
    calc
      firstWheelAtOrAfter.seek q r 0 ≤ q * wheelModulus + r := hseek
      _ = n := by
        simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          using hnrepr.symm
  exact le_antisymm hle (firstWheel_ge n hn8)

theorem firstWheel_le_of_represented {x n : ℕ} (hxn : x ≤ n)
    (hn : represented n) :
    firstWheelAtOrAfter x ≤ n := by
  have hn8 : 8 ≤ n := by
    have h := represented_ge_eleven_pre hn
    omega
  rcases hn with ⟨_, hnres⟩
  generalize hqx : x / wheelModulus = qx
  generalize hrx : x % wheelModulus = rx
  generalize hqn : n / wheelModulus = qn
  generalize hrn : n % wheelModulus = rn
  have hrxlt : rx < wheelModulus := by
    rw [← hrx]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hrnlt : rn < wheelModulus := by
    rw [← hrn]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hxrepr : x = rx + wheelModulus * qx := by
    rw [← hrx, ← hqx]
    exact (Nat.mod_add_div x wheelModulus).symm
  have hnrepr : n = rn + wheelModulus * qn := by
    rw [← hrn, ← hqn]
    exact (Nat.mod_add_div n wheelModulus).symm
  have hnres' := hnres
  rw [hrn] at hnres'
  have hresn : residueRank rn < 48 :=
    of_decide_eq_true (by simpa [isWheelResidue] using hnres')
  obtain ⟨j, hjr, _⟩ := residueRank_mem_index hrnlt hresn
  have hqle : qx ≤ qn := by
    have hdiv := Nat.div_le_div_right (c := wheelModulus) hxn
    rw [hqx, hqn] at hdiv
    exact hdiv
  unfold firstWheelAtOrAfter
  rw [hqx, hrx]
  by_cases hsame : qx = qn
  · have hrxle : rx ≤ rn := by
      have hxrepr' := hxrepr
      have hnrepr' := hnrepr
      norm_num [wheelModulus] at hxrepr' hnrepr'
      omega
    have hseek := firstWheel_seek_le_target qx rx j 0 hrxlt
      (by rw [hjr]; exact hrxle) (by omega) (by omega)
    rw [hjr] at hseek
    calc
        firstWheelAtOrAfter.seek qx rx 0 ≤ qx * wheelModulus + rn := hseek
      _ = n := by
        simpa [hsame, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          using hnrepr.symm
  · have hq_lt : qx < qn := by omega
    have hseek := firstWheel_seek_le_fallback qx rx 0 hrxlt (by norm_num)
    have hfirst0 : wheelResidues[0]! = 1 := by decide
    have hrnpos : 0 < rn := by
      rw [← hjr]
      exact wheelResidue_pos j
    norm_num [wheelModulus, hfirst0] at hseek ⊢
    norm_num [wheelModulus] at hxrepr hnrepr
    omega

theorem lastWheelBefore_is_wheel_or_zero {hi : ℕ} (hhi : 12 ≤ hi) :
    lastWheelBefore hi = 0 ∨
      isWheelResidue ((lastWheelBefore hi) % wheelModulus) = true := by
  generalize hq : (hi - 1) / wheelModulus = q
  generalize hr : (hi - 1) % wheelModulus = r
  have hrlt : r < wheelModulus := by
    rw [← hr]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hnot : ¬ hi ≤ 8 := by omega
  unfold lastWheelBefore
  rw [if_neg hnot, hq, hr]
  exact lastWheel_seek_is_wheel_or_zero q r 0 (by norm_num)

theorem lastWheel_ge_of_represented_aux {n hi : ℕ} (hn : represented n)
    (hnh : n < hi) : n ≤ lastWheelBefore hi := by
  have hn11 := represented_ge_eleven_pre hn
  have hhi : 12 ≤ hi := by omega
  generalize hq : (hi - 1) / wheelModulus = q
  generalize hr : (hi - 1) % wheelModulus = r
  generalize hqn : n / wheelModulus = qn
  generalize hrn : n % wheelModulus = rn
  have hrlt : r < wheelModulus := by
    rw [← hr]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hrnlt : rn < wheelModulus := by
    rw [← hrn]
    exact Nat.mod_lt _ (by norm_num [wheelModulus])
  have hirepr : hi - 1 = r + wheelModulus * q := by
    rw [← hr, ← hq]
    exact (Nat.mod_add_div (hi - 1) wheelModulus).symm
  have hnrepr : n = rn + wheelModulus * qn := by
    rw [← hrn, ← hqn]
    exact (Nat.mod_add_div n wheelModulus).symm
  have hnhi : n ≤ hi - 1 := by omega
  have hqnle : qn ≤ q := by
    have hdiv := Nat.div_le_div_right (c := wheelModulus) hnhi
    rw [hqn, hq] at hdiv
    exact hdiv
  have hnres : residueRank rn < 48 := by
    have h := hn.2
    rw [hrn] at h
    exact of_decide_eq_true (by simpa [isWheelResidue] using h)
  obtain ⟨j, hjr, _⟩ := residueRank_mem_index hrnlt hnres
  have hseek : n ≤ lastWheelBefore.seek q r 0 := by
    by_cases hsame : qn = q
    · have hnrle : rn ≤ r := by
        have hnrepr' := hnrepr
        have hirepr' := hirepr
        norm_num [wheelModulus] at hnrepr' hirepr'
        omega
      have hraw := lastWheel_seek_ge_target q r j 0 hrlt
        (by rw [hjr]; exact hnrle) (by omega) (by omega)
      have hraw' : q * wheelModulus + rn ≤
          lastWheelBefore.seek q r 0 := by
        simpa [hjr] using hraw
      calc
        n = rn + wheelModulus * qn := hnrepr
        _ = rn + wheelModulus * q := by rw [hsame]
        _ = q * wheelModulus + rn := by
          simp [Nat.mul_comm, Nat.add_comm]
        _ ≤ lastWheelBefore.seek q r 0 := hraw'
    · have hq_lt : qn < q := by omega
      have hraw := lastWheel_seek_ge_previous q r 0 (by norm_num) (by omega)
      have hbound : n ≤ (q - 1) * wheelModulus + wheelResidues[47]! := by
        have hnrepr' := hnrepr
        have hreslt : rn < 210 := by simpa [wheelModulus] using hrnlt
        have hlast : wheelResidues[47]! = 209 := by decide
        norm_num [wheelModulus, hlast] at hnrepr' ⊢
        omega
      exact hbound.trans hraw
  have hnot : ¬ hi ≤ 8 := by omega
  unfold lastWheelBefore
  rw [if_neg hnot, hq, hr]
  exact hseek

theorem lastWheel_ge_of_represented {n hi : ℕ} (hn : represented n)
    (hnh : n < hi) : n ≤ lastWheelBefore hi :=
  lastWheel_ge_of_represented_aux hn hnh

theorem lastWheel_represented_of_exists {hi : ℕ}
    (h : ∃ n, represented n ∧ n < hi) :
    represented (lastWheelBefore hi) := by
  rcases h with ⟨n, hn, hnh⟩
  have hn11 := represented_ge_eleven_pre hn
  have hge := lastWheel_ge_of_represented_aux hn hnh
  have hnonzero : lastWheelBefore hi ≠ 0 := by
    intro hz
    rw [hz] at hge
    omega
  have hor := lastWheelBefore_is_wheel_or_zero
    (hi := hi) (by omega)
  rcases hor with hz | hres
  · exact (hnonzero hz).elim
  · exact ⟨by omega, hres⟩

theorem residueRank_mono_bridge {a b : ℕ} (ha : a < wheelModulus)
    (hb : b < wheelModulus) (hares : residueRank a < 48)
    (hbres : residueRank b < 48) (hab : a ≤ b) :
    residueRank a ≤ residueRank b :=
  residueRank_mono ha hb hares hbres hab

theorem globalSlot_mono_represented {a b : ℕ} (hab : a ≤ b)
    (ha : represented a) (hb : represented b) :
    globalSlot a ≤ globalSlot b := by
  rcases ha with ⟨ha8, hares⟩
  rcases hb with ⟨hb8, hbres⟩
  unfold globalSlot
  generalize hqa : a / wheelModulus = qa
  generalize hra : a % wheelModulus = ra
  generalize hqb : b / wheelModulus = qb
  generalize hrb : b % wheelModulus = rb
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
  have hqle : qa ≤ qb := by
    have hdiv := Nat.div_le_div_right (c := wheelModulus) hab
    rw [hqa, hqb] at hdiv
    exact hdiv
  have hram : residueRank ra < 48 := by
    have hares' := hares
    rw [hra] at hares'
    exact of_decide_eq_true (by simpa [isWheelResidue] using hares')
  have hrbm : residueRank rb < 48 := by
    have hbres' := hbres
    rw [hrb] at hbres'
    exact of_decide_eq_true (by simpa [isWheelResidue] using hbres')
  by_cases hsame : qa = qb
  · have hrbd' : b = rb + wheelModulus * qa := by
      calc
        b = rb + wheelModulus * qb := hrbd
        _ = rb + wheelModulus * qa := by rw [hsame]
    have hrl : ra ≤ rb := by
      have hab' : ra + wheelModulus * qa ≤ rb + wheelModulus * qa := by
        calc
          ra + wheelModulus * qa = a := hrad.symm
          _ ≤ b := hab
          _ = rb + wheelModulus * qa := hrbd'
      omega
    have hrank := residueRank_mono_bridge hral hrbl hram hrbm hrl
    omega
  · have hq_lt : qa < qb := by omega
    omega

theorem firstWheel_at_eight : firstWheelAtOrAfter 8 = 11 := by
  have hrep := firstWheel_represented 8 (by norm_num)
  have hge : 11 ≤ firstWheelAtOrAfter 8 := represented_ge_eleven_pre hrep
  have hseek := firstWheel_seek_le_target 0 8 1 0
    (by norm_num [wheelModulus]) (by decide) (by norm_num) (by norm_num)
  have hle : firstWheelAtOrAfter 8 ≤ 11 := by
    change firstWheelAtOrAfter.seek 0 8 0 ≤ 11
    have hvalue : wheelResidues[1]! = 11 := by decide
    simpa [hvalue] using hseek
  exact le_antisymm hle hge

theorem first_le_last_of_represented {lo hi n : ℕ}
    (hlo : lo ≤ n) (hnh : n < hi) (hn : represented n) :
    firstWheelAtOrAfter (max lo 8) ≤ lastWheelBefore hi := by
  have hn8 := hn.1
  exact le_trans
    (firstWheel_le_of_represented (by omega) hn)
    (lastWheel_ge_of_represented hn hnh)

theorem localSlot_lt_slotCount_of_represented {lo hi n : ℕ}
    (hlo : lo ≤ n) (hnh : n < hi) (hn : represented n) :
    localSlot lo n < slotCount lo hi := by
  have hn8 := hn.1
  let first := firstWheelAtOrAfter (max lo 8)
  let last := lastWheelBefore hi
  have hfirstle : first ≤ n := by
    exact firstWheel_le_of_represented (by omega) hn
  have hnlelast : n ≤ last := by
    exact lastWheel_ge_of_represented hn hnh
  have hfl : first ≤ last := le_trans hfirstle hnlelast
  have hfirstrep : represented first := by
    exact firstWheel_represented (max lo 8) (by omega)
  have hlastrep : represented last := by
    exact lastWheel_represented_of_exists ⟨n, hn, hnh⟩
  have hfirstmono : globalSlot first ≤ globalSlot n :=
    globalSlot_mono_represented hfirstle hfirstrep hn
  have hlastmono : globalSlot n ≤ globalSlot last :=
    globalSlot_mono_represented hnlelast hn hlastrep
  have hcount : slotCount lo hi = globalSlot last + 1 - globalSlot first := by
    have hlohi : lo < hi := by omega
    have hcount' := slotCount_uses_global_coordinates hlohi hfl
    simpa [first, last] using hcount'
  dsimp [localSlot, firstSlotAtOrAfter]
  rw [hcount]
  have hslot : globalSlot n - globalSlot first <
      globalSlot last + 1 - globalSlot first := by omega
  simpa [first, last] using hslot

theorem emptyFlags_get (h : i < slotCount lo hi) :
    flagValue (emptyFlags lo hi) i = 1 := by
  simp [flagValue, emptyFlags, ByteArray.get!, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_replicate, h]

theorem flagSet_get_self (flags : ByteArray) (h : i < flags.size) :
    flagValue (flagSet flags i) i = 0 := by
  unfold flagValue flagSet ByteArray.get!
  cases flags with
  | mk data =>
    exact Array.getElem!_set!_self data i 0 h

end Gap6
