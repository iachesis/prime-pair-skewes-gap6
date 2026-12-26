import Gap6.PairSieve
import Mathlib.FieldTheory.Finite.Basic

namespace Gap6

/-! Ordinary arithmetic facts for the strike cursor's CRT start.

    This is intentionally separate from the wheel-index bridge.  It contains
    no generated prefix data, certificate object, or native computation. -/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

theorem modPow_loop_spec (modulus b e acc : ℕ) (hm : 0 < modulus)
    (hacc : acc < modulus) :
    Gap6.modPow.loop modulus b e acc = (acc * b ^ e) % modulus := by
  induction e using Nat.strong_induction_on generalizing b acc with
  | h e ih =>
    cases e with
    | zero => simp [Gap6.modPow.loop, Nat.mod_eq_of_lt hacc]
    | succ e =>
      rw [Gap6.modPow.loop]
      split_ifs with hodd
      · rw [ih ((e + 1) / 2) (by omega) ((b * b) % modulus)
          ((acc * b) % modulus) (Nat.mod_lt _ hm)]
        have hpow : ((b * b) % modulus) ^ ((e + 1) / 2) ≡
            (b * b) ^ ((e + 1) / 2) [MOD modulus] :=
          Nat.ModEq.pow _ (Nat.mod_modEq (b * b) modulus)
        have hmul : ((acc * b) % modulus) * ((b * b) % modulus) ^
              ((e + 1) / 2) ≡
            (acc * b) * (b * b) ^ ((e + 1) / 2) [MOD modulus] :=
          (Nat.mod_modEq (acc * b) modulus).mul hpow
        change (((acc * b) % modulus) * ((b * b) % modulus) ^
          ((e + 1) / 2)) % modulus = _
        rw [hmul]
        have hpow' : b ^ (e + 1) = b * (b * b) ^ ((e + 1) / 2) := by
          calc
            b ^ (e + 1) = b ^ (2 * ((e + 1) / 2) + 1) := by congr 2 <;> omega
            _ = b * (b * b) ^ ((e + 1) / 2) := by
              rw [pow_succ, pow_mul]
              ring_nf
        rw [hpow']
        congr 1
        ring
      · rw [ih ((e + 1) / 2) (by omega) ((b * b) % modulus) acc hacc]
        have hpow : ((b * b) % modulus) ^ ((e + 1) / 2) ≡
            (b * b) ^ ((e + 1) / 2) [MOD modulus] :=
          Nat.ModEq.pow _ (Nat.mod_modEq (b * b) modulus)
        have hmul : acc * ((b * b) % modulus) ^ ((e + 1) / 2) ≡
            acc * (b * b) ^ ((e + 1) / 2) [MOD modulus] :=
          (Nat.ModEq.refl _).mul hpow
        change (acc * ((b * b) % modulus) ^ ((e + 1) / 2)) % modulus = _
        rw [hmul]
        have hpow' : b ^ (e + 1) = (b * b) ^ ((e + 1) / 2) := by
          calc
            b ^ (e + 1) = b ^ (2 * ((e + 1) / 2)) := by congr 2 <;> omega
            _ = (b * b) ^ ((e + 1) / 2) := by
              rw [pow_mul]
              simp [pow_two]
        rw [hpow']

theorem modPow_spec (base exponent modulus : ℕ) (hm : 1 < modulus) :
    modPow base exponent modulus = base ^ exponent % modulus := by
  unfold modPow
  split
  · omega
  · rw [modPow_loop_spec modulus (base % modulus) exponent 1 (by omega) (by omega)]
    simp only [one_mul]
    exact Nat.ModEq.pow exponent (Nat.mod_modEq base modulus)

theorem prime_coprime_210 {q : ℕ} (hq : Nat.Prime q) (h7 : 7 < q) :
    Nat.Coprime 210 q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro h
  have h' : q ∣ 2 * 3 * 5 * 7 := by
    norm_num
    exact h
  rcases (hq.dvd_mul).mp h' with h235 | h7'
  · rcases (hq.dvd_mul).mp h235 with h23 | h5
    · rcases (hq.dvd_mul).mp h23 with h2 | h3
      · have := Nat.le_of_dvd (by norm_num : 0 < 2) h2
        omega
      · have := Nat.le_of_dvd (by norm_num : 0 < 3) h3
        omega
    · have := Nat.le_of_dvd (by norm_num : 0 < 5) h5
      omega
  · have := Nat.le_of_dvd (by norm_num : 0 < 7) h7'
    omega

theorem inv210_mul_modEq_one {q : ℕ} (hq : Nat.Prime q) (h7 : 7 < q) :
    210 * inv210 q ≡ 1 [MOD q] := by
  have hcop : Nat.Coprime 210 q := prime_coprime_210 hq h7
  have hfermat : 210 ^ (q - 1) ≡ 1 [MOD q] :=
    Nat.ModEq.pow_card_sub_one_eq_one hq hcop
  have hpow : (210 % q) ^ (q - 2) ≡ 210 ^ (q - 2) [MOD q] :=
    Nat.ModEq.pow _ (Nat.mod_modEq 210 q)
  have hpow' : ((210 % q) ^ (q - 2)) % q ≡
      210 ^ (q - 2) [MOD q] :=
    (Nat.mod_modEq ((210 % q) ^ (q - 2)) q).trans hpow
  have hinv : inv210 q ≡ 210 ^ (q - 2) [MOD q] := by
    have hmp : modPow (210 % q) (q - 2) q =
        (210 % q) ^ (q - 2) % q := modPow_spec _ _ _ (by omega)
    rw [inv210, hmp]
    exact hpow'
  have hmul : 210 * inv210 q ≡ 210 * 210 ^ (q - 2) [MOD q] :=
    (Nat.ModEq.refl _).mul hinv
  have hpow_succ : 210 * 210 ^ (q - 2) = 210 ^ (q - 1) := by
    have hqsub : q - 1 = (q - 2) + 1 := by omega
    rw [hqsub, pow_succ]
    ring
  rw [hpow_succ] at hmul
  exact hmul.trans hfermat

theorem crtFirst_dvd {q r : ℕ} (hq : Nat.Prime q) (h7 : 7 < q)
    (hr : r < wheelModulus) :
    q ∣ crtFirst q r := by
  have hinv := inv210_mul_modEq_one hq h7
  have ha : (q - r % q) % q ≡ q - r % q [MOD q] :=
    Nat.mod_modEq _ _
  have hprod : 210 * ((q - r % q) % q * inv210 q) ≡
      q - r % q [MOD q] := by
    have h := ha.mul hinv
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hprod' : 210 * (((q - r % q) % q * inv210 q) % q) ≡
      q - r % q [MOD q] := by
    exact (Nat.mod_modEq ((q - r % q) % q * inv210 q) q).mul_left 210 |>.trans hprod
  have hsum : r + (q - r % q) ≡ 0 [MOD q] := by
    calc
      r + (q - r % q) ≡ r % q + (q - r % q) [MOD q] :=
        (Nat.mod_modEq r q).symm.add_right _
      _ = q := by
        have hqpos : 0 < q := hq.pos
        have hrem : r % q < q := Nat.mod_lt _ hqpos
        omega
      _ ≡ 0 [MOD q] := by simp [Nat.ModEq]
  have htotal : r + 210 * (((q - r % q) % q * inv210 q) % q) ≡
      0 [MOD q] := by
    exact hprod'.add_left r |>.trans hsum
  exact Nat.modEq_zero_iff_dvd.mp htotal

theorem crtFirst_lt {q r : ℕ} (hq : Nat.Prime q) (hr : r < wheelModulus) :
    crtFirst q r < wheelModulus * q := by
  unfold crtFirst wheelModulus
  have hqpos : 0 < q := hq.pos
  have hrem : ((q - r % q) % q * inv210 q) % q < q :=
    Nat.mod_lt _ hqpos
  have hr210 : r < 210 := by simpa [wheelModulus] using hr
  omega

theorem crtFirst_residue {q r : ℕ} (hr : r < wheelModulus) :
    crtFirst q r % wheelModulus = r % wheelModulus := by
  unfold crtFirst wheelModulus
  simp [Nat.add_mod, Nat.mul_mod]

end Gap6
