import Gap6.PairSieve

namespace Gap6

def lastD (fallback : ℕ) : List ℕ → ℕ
  | [] => fallback
  | x :: xs => lastD x xs

@[simp] theorem lastD_nil (fallback : ℕ) : lastD fallback [] = fallback := rfl

@[simp] theorem lastD_append_singleton (fallback : ℕ) (xs : List ℕ) (p : ℕ) :
    lastD fallback (xs ++ [p]) = p := by
  induction xs generalizing fallback with
  | nil => rfl
  | cons x xs ih => exact ih x

def Window (seen : List ℕ) : List ℕ :=
  seen.filter (fun q => lastD 0 seen ≤ q + 6)

def AllPrime : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ AllPrime ps

def StrictInc : List ℕ → Prop := List.Pairwise (· < ·)

theorem find_gap6 (xs : List ℕ) (p : ℕ) (hpos : ∀ q ∈ xs, 0 < q) :
    xs.find? (fun q => q + 6 = p) =
      if p - 6 ∈ xs then some (p - 6) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hpos' : ∀ q ∈ xs, 0 < q := by
      intro q hq
      exact hpos q (List.mem_cons_of_mem x hq)
    by_cases hx : x + 6 = p
    · have hxp : x = p - 6 := by omega
      have hp : p - 6 + 6 = p := by omega
      simp [List.find?, hxp, hp]
    · have hne : p - 6 ≠ x := by
        intro hxp
        subst x
        by_cases hp6 : 6 ≤ p
        · exact hx (by omega)
        · have hp0 : p - 6 = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hmem : 0 ∈ (p - 6) :: xs := by simp [hp0]
          exact (hpos 0 hmem).false
      have hx' : ¬ decide (x + 6 = p) = true := by simpa using hx
      simp [List.find?, hx', ih hpos', hne]

theorem lastD_le_of_mem_lt_aux (fallback : ℕ) (seen : List ℕ) (p : ℕ)
    (hfallback : fallback ≤ p) (hupper : ∀ q ∈ seen, q < p) :
    lastD fallback seen ≤ p := by
  induction seen generalizing fallback with
  | nil => exact hfallback
  | cons x xs ih =>
    simp only [lastD]
    exact ih x (Nat.le_of_lt (hupper x (by simp)))
      (fun q hq => hupper q (List.mem_cons_of_mem x hq))

theorem lastD_le_of_mem_lt (seen : List ℕ) (p : ℕ)
    (hupper : ∀ q ∈ seen, q < p) :
    lastD 0 seen ≤ p :=
  lastD_le_of_mem_lt_aux 0 seen p (by omega) hupper

theorem mem_window_of_mem_gap (seen : List ℕ) (p : ℕ) (q : ℕ)
    (hmem : q ∈ seen) (hgap : q + 6 = p)
    (hupper : ∀ r ∈ seen, r < p) :
    q ∈ Window seen := by
  rw [Window, List.mem_filter]
  exact ⟨hmem, by
    simp only [decide_eq_true_eq]
    have hlast := lastD_le_of_mem_lt seen p hupper
    omega⟩

theorem mem_window_implies_mem (seen : List ℕ) (q : ℕ)
    (hmem : q ∈ Window seen) : q ∈ seen := by
  exact (List.mem_filter.mp hmem).1

theorem pushPrimeWithEvent_event
    (state : PairScanState) (seen : List ℕ) (p : ℕ)
    (hwindow : state.previousPrimes.toList = Window seen)
    (hpos : ∀ q ∈ seen, 0 < q)
    (hupper : ∀ q ∈ seen, q < p) :
    (pushPrimeWithEvent state p).2 =
      if p - 6 ∈ seen then some (p - 6) else none := by
  have hposWindow : ∀ q ∈ state.previousPrimes.toList, 0 < q := by
    intro q hq
    have hq' : q ∈ Window seen := by simpa [hwindow] using hq
    exact hpos q (mem_window_implies_mem seen q hq')
  have hfind : state.previousPrimes.find? (fun q => q + 6 = p) =
      if p - 6 ∈ seen then some (p - 6) else none := by
    have hfindList := find_gap6 state.previousPrimes.toList p hposWindow
    have hmemiff : p - 6 ∈ state.previousPrimes.toList ↔ p - 6 ∈ seen := by
      constructor
      · intro hq
        have hq' : p - 6 ∈ Window seen := by simpa only [hwindow] using hq
        exact mem_window_implies_mem seen (p - 6) hq'
      · intro hq
        have hgap : p - 6 + 6 = p := by
          have hqpos : 0 < p - 6 := hpos (p - 6) hq
          omega
        have hw := mem_window_of_mem_gap seen p (p - 6) hq hgap hupper
        simpa only [hwindow] using hw
    have hfindArray : state.previousPrimes.find? (fun q => q + 6 = p) =
        if p - 6 ∈ state.previousPrimes.toList then some (p - 6) else none := by
      rw [← Array.find?_toList]
      exact hfindList
    by_cases hs : p - 6 ∈ state.previousPrimes.toList
    · have hseen : p - 6 ∈ seen := hmemiff.mp hs
      simpa [hs, hseen] using hfindArray
    · have hseen : ¬ p - 6 ∈ seen := by
        intro hseen
        exact hs (hmemiff.mpr hseen)
      simpa [hs, hseen] using hfindArray
  by_cases hm : p - 6 ∈ seen
  · have hfind' : state.previousPrimes.find? (fun q => q + 6 = p) =
        some (p - 6) := by simpa [hm] using hfind
    simp [pushPrimeWithEvent, hfind', hm]
  · have hfind' : state.previousPrimes.find? (fun q => q + 6 = p) = none := by
      simpa [hm] using hfind
    simp [pushPrimeWithEvent, hfind', hm]

theorem pushPrimeWithEvent_window
    (state : PairScanState) (seen : List ℕ) (p : ℕ)
    (hwindow : state.previousPrimes.toList = Window seen)
    (hupper : ∀ q ∈ seen, q < p) :
    (pushPrimeWithEvent state p).1.previousPrimes.toList = Window (seen ++ [p]) := by
  have hlast : lastD 0 seen ≤ p := lastD_le_of_mem_lt seen p hupper
  have hfilter :
      List.filter (fun a => decide (p ≤ a + 6) &&
        decide (lastD 0 seen ≤ a + 6)) seen =
      List.filter (fun a => decide (p ≤ a + 6)) seen := by
    apply List.filter_congr
    intro a ha
    by_cases hpa : p ≤ a + 6
    · have hla : lastD 0 seen ≤ a + 6 := le_trans hlast hpa
      simp [hpa, hla]
    · simp [hpa]
  cases hfind : state.previousPrimes.find? (fun q => q + 6 = p) <;>
    simp [pushPrimeWithEvent, hfind, Window, lastD_append_singleton,
      hwindow, Array.toList_filter, Array.toList_push, List.filter_append, hfilter]

theorem pushPrimeWithEvent_semantic
    (state : PairScanState) (seen : List ℕ) (p q : ℕ)
    (hwindow : state.previousPrimes.toList = Window seen)
    (hpos : ∀ r ∈ seen, 0 < r)
    (hall : ∀ r ∈ seen, Nat.Prime r)
    (hupper : ∀ r ∈ seen, r < p)
    (hcomplete : ∀ r, Nat.Prime r → r < p → r ∈ seen)
    (hp : Nat.Prime p) :
    ((pushPrimeWithEvent state p).2 = some q) ↔ Pair 6 q ∧ q + 6 = p := by
  have hevent := pushPrimeWithEvent_event state seen p hwindow hpos hupper
  constructor
  · intro hq
    have heq : q = p - 6 := by
      rw [hevent] at hq
      split at hq <;> simp_all
    have hmem : p - 6 ∈ seen := by
      by_contra hnot
      rw [hevent, if_neg hnot] at hq
      simp at hq
    have hprime : Nat.Prime (p - 6) := hall _ hmem
    have hgap : q + 6 = p := by
      rw [heq]
      have hpos' := hpos (p - 6) hmem
      omega
    constructor
    · refine ⟨?_, ?_⟩
      · simpa [heq] using hprime
      · rw [hgap]
        exact hp
    · exact hgap
  · rintro ⟨⟨hqprime, hpupper⟩, hgap⟩
    have hq_lt : q < p := by omega
    have hqmem : q ∈ seen := hcomplete q hqprime hq_lt
    have hsub : p - 6 = q := by omega
    have hmem : p - 6 ∈ seen := by simpa [hsub] using hqmem
    rw [hevent]
    rw [if_pos hmem]
    exact congrArg some hsub

end Gap6
