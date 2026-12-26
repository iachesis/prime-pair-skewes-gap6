import Gap6.SieveCorrectness
import Gap6.Chunked.ChunkReducerSemantics
import Gap6.Chunked.ChunkSeekSemantics
import Gap6.Chunked.ChunkRuntime

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Semantic prime streams for the chunk runtime.

    These definitions contain no generated primes.  The ordinary proofs below
    establish both the exact wheel scan order and its relation to the actual
    chunk reducer. -/

def semanticSmallPrimes (lo hi : ℕ) : List ℕ :=
  [2, 3, 5, 7].filter (fun p => decide (lo ≤ p ∧ p < hi))

def semanticScanResidues (lo hi block residue : ℕ) : List ℕ :=
  if h : residue < 48 then
    let n := block * wheelModulus + wheelResidues[residue]!
    let tail := semanticScanResidues lo hi block (residue + 1)
    if lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n then n :: tail else tail
  else []
termination_by 48 - residue
decreasing_by omega

def semanticScanBlocks (lo hi block : ℕ) : List ℕ :=
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  if h : block < lastBlock then
    semanticScanResidues lo hi block 0 ++
      semanticScanBlocks lo hi (block + 1)
  else []
termination_by ((hi + wheelModulus - 1) / wheelModulus) - block
decreasing_by omega

def semanticSegmentPrimes (lo hi : ℕ) : List ℕ :=
  semanticSmallPrimes lo hi ++ semanticScanBlocks lo hi (lo / wheelModulus)

def semanticRunPrimes (lo hi : ℕ) : List ℕ :=
  if h : lo < hi then
    let segmentHi := min hi (lo + sieveSpan)
    semanticSegmentPrimes lo segmentHi ++ semanticRunPrimes segmentHi hi
  else []
termination_by hi - lo
decreasing_by
  have hsegment : lo < min hi (lo + sieveSpan) := by
    rw [Nat.lt_min]
    exact ⟨h, by norm_num [sieveSpan]⟩
  omega

theorem wheel_candidate_represented {lo hi block residue : ℕ}
    (hresidue : residue < 48) (hnlo : lo ≤ block * wheelModulus +
      wheelResidues[residue]!)
    (hnhi : block * wheelModulus + wheelResidues[residue]! < hi)
    (hn7 : 7 < block * wheelModulus + wheelResidues[residue]!) :
    represented (block * wheelModulus + wheelResidues[residue]!) := by
  let n := block * wheelModulus + wheelResidues[residue]!
  have hwr : wheelResidues[residue]! < wheelModulus :=
    wheelResidue_lt ⟨residue, hresidue⟩
  have hmod : n % wheelModulus = wheelResidues[residue]! := by
    dsimp [n]
    rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt hwr]
  refine ⟨hn7, ?_⟩
  apply of_decide_eq_true
  simpa [isWheelResidue, hmod, Nat.mod_eq_of_lt hwr] using
    (wheelResidue_rank_lt ⟨residue, hresidue⟩)

theorem semanticScanResidues_mem_coordinate
    {lo hi block residue : ℕ} :
    ∀ p, p ∈ semanticScanResidues lo hi block residue →
      ∃ k, residue ≤ k ∧ k < 48 ∧
        p = block * wheelModulus + wheelResidues[k]! ∧
        lo ≤ p ∧ p < hi ∧ 7 < p ∧ Nat.Prime p := by
  induction hd : 48 - residue using Nat.strong_induction_on
      generalizing residue with
  | h d ih =>
      intro p hp
      unfold semanticScanResidues at hp
      split at hp
      · have hresidue : residue < 48 := by assumption
        let n := block * wheelModulus + wheelResidues[residue]!
        by_cases hcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n
        · dsimp [n] at hcond
          rw [if_pos hcond] at hp
          have hpcons : p ∈
              (block * wheelModulus + wheelResidues[residue]!) ::
                semanticScanResidues lo hi block (residue + 1) := by
            simpa [hcond] using hp
          rcases List.mem_cons.mp hpcons with hpn | htail
          · rw [hpn]
            exact ⟨residue, le_rfl, hresidue, rfl, hcond.1,
              hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
          · have htail' := ih (48 - (residue + 1)) (by omega)
              (residue := residue + 1) (by rfl) p htail
            rcases htail' with ⟨k, hkres, hk48, hpk, hpklo, hpkhi,
              hpk7, hpkprime⟩
            exact ⟨k, by omega, hk48, hpk, hpklo, hpkhi, hpk7, hpkprime⟩
        · dsimp [n] at hcond
          rw [if_neg hcond] at hp
          have htail' := ih (48 - (residue + 1)) (by omega)
            (residue := residue + 1) (by rfl) p hp
          rcases htail' with ⟨k, hkres, hk48, hpk, hpklo, hpkhi,
            hpk7, hpkprime⟩
          exact ⟨k, by omega, hk48, hpk, hpklo, hpkhi, hpk7, hpkprime⟩
      · simp at hp

theorem semanticScanResidues_pairwise
    {lo hi block residue : ℕ} :
    List.Pairwise (· < ·) (semanticScanResidues lo hi block residue) := by
  induction hd : 48 - residue using Nat.strong_induction_on
      generalizing residue with
  | h d ih =>
      unfold semanticScanResidues
      split
      · have hresidue : residue < 48 := by assumption
        let n := block * wheelModulus + wheelResidues[residue]!
        by_cases hcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n
        · dsimp [n] at hcond ⊢
          rw [if_pos hcond]
          constructor
          · intro p hp
            have hcoord := semanticScanResidues_mem_coordinate
              (lo := lo) (hi := hi) (block := block)
              (residue := residue + 1) p hp
            rcases hcoord with ⟨k, hkres, hk48, hpk, hpklo, hpkhi,
              hpk7, hpkprime⟩
            have hkl : residue < k := by omega
            have hvals := wheelResidues_strictMono_fin
              (⟨residue, hresidue⟩ : Fin 48)
              (⟨k, hk48⟩ : Fin 48) hkl
            have hltadd := Nat.add_lt_add_left hvals (block * wheelModulus)
            have hrespos : residue < wheelResidues.size := by
              simpa [wheelResidues_length] using hresidue
            have hkpos : k < wheelResidues.size := by
              simpa [wheelResidues_length] using hk48
            have hresbang : wheelResidues[residue]! = wheelResidues[residue] := by
              rw [getElem!_pos wheelResidues residue hrespos]
            have hkb : wheelResidues[k]! = wheelResidues[k] := by
              rw [getElem!_pos wheelResidues k hkpos]
            rw [hpk]
            simpa [n, hresbang, hkb] using hltadd
          · have htail := ih (48 - (residue + 1)) (by omega)
              (residue := residue + 1) (by rfl)
            exact htail
        · dsimp [n] at hcond ⊢
          rw [if_neg hcond]
          exact ih (48 - (residue + 1)) (by omega)
            (residue := residue + 1) (by rfl)
      · simp

theorem semanticScanBlocks_mem_coordinate
    {lo hi block : ℕ} :
    ∀ p, p ∈ semanticScanBlocks lo hi block →
      ∃ b k, block ≤ b ∧ b < (hi + wheelModulus - 1) / wheelModulus ∧
        k < 48 ∧ p = b * wheelModulus + wheelResidues[k]! ∧
        lo ≤ p ∧ p < hi ∧ 7 < p ∧ Nat.Prime p := by
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  induction hd : lastBlock - block using Nat.strong_induction_on
      generalizing block with
  | h d ih =>
      intro p hp
      rw [semanticScanBlocks] at hp
      split at hp
      · have hblock : block < lastBlock := by assumption
        rcases List.mem_append.mp hp with hp | hp
        · have hcoord := semanticScanResidues_mem_coordinate
            (lo := lo) (hi := hi) (block := block) (residue := 0) p hp
          rcases hcoord with ⟨k, hk48, hkl48, hpk, hpklo, hpkhi,
            hpk7, hpkprime⟩
          exact ⟨block, k, le_rfl, by simpa [lastBlock] using hblock,
            hkl48, hpk, hpklo, hpkhi, hpk7, hpkprime⟩
        · have hcoord := ih (lastBlock - (block + 1)) (by omega)
            (block := block + 1) (by rfl) p hp
          rcases hcoord with ⟨b, k, hblockb, hblast, hk48, hpk,
            hpklo, hpkhi, hpk7, hpkprime⟩
          exact ⟨b, k, by omega, hblast, hk48, hpk, hpklo, hpkhi,
            hpk7, hpkprime⟩
      · simp at hp

theorem semanticScanBlocks_pairwise
    {lo hi block : ℕ} :
    List.Pairwise (· < ·) (semanticScanBlocks lo hi block) := by
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  induction hd : lastBlock - block using Nat.strong_induction_on
      generalizing block with
  | h d ih =>
      rw [semanticScanBlocks]
      split
      · have hblock : block < lastBlock := by assumption
        apply List.pairwise_append.mpr
        refine ⟨semanticScanResidues_pairwise, ?_, ?_⟩
        · exact ih (lastBlock - (block + 1)) (by omega)
            (block := block + 1) (by rfl)
        · intro p hp q hq
          have hpcoord := semanticScanResidues_mem_coordinate
            (lo := lo) (hi := hi) (block := block) (residue := 0) p hp
          have hqcoord := semanticScanBlocks_mem_coordinate
            (lo := lo) (hi := hi) (block := block + 1) q hq
          rcases hpcoord with ⟨kp, hkp0, hkp48, hpp, hp0, hp1,
            hp7, hpprime⟩
          rcases hqcoord with ⟨bq, kq, hblockq, hblast, hkq48, hqq,
            hq0, hq1, hq7, hqprime⟩
          have hpr : wheelResidues[kp]! < wheelModulus :=
            wheelResidue_lt ⟨kp, hkp48⟩
          have hqr : wheelResidues[kq]! < wheelModulus :=
            wheelResidue_lt ⟨kq, hkq48⟩
          norm_num [wheelModulus] at hpr hqr hpp hqq hblockq ⊢
          omega
      · simp

theorem semanticSmallPrimes_spec (lo hi : ℕ) :
    ∀ p, p ∈ semanticSmallPrimes lo hi →
      lo ≤ p ∧ p < hi ∧ Nat.Prime p := by
  intro p hp
  simp only [semanticSmallPrimes, List.mem_filter, decide_eq_true_eq] at hp
  rcases hp with ⟨hpconst, hprange⟩
  simp at hpconst
  rcases hpconst with rfl | rfl | rfl | rfl <;> norm_num at * <;> omega

theorem semanticSmallPrimes_pairwise (lo hi : ℕ) :
    List.Pairwise (· < ·) (semanticSmallPrimes lo hi) := by
  unfold semanticSmallPrimes
  rw [List.pairwise_filter]
  simp only [List.pairwise_cons]
  simp at *

theorem prime_wheel_coordinate {p : ℕ} (hp : Nat.Prime p) (h7 : 7 < p) :
    ∃ b k, k < 48 ∧ p = b * wheelModulus + wheelResidues[k]! := by
  have hcop : Nat.Coprime (p % wheelModulus) wheelModulus := by
    apply (ZMod.coprime_mod_iff_coprime p wheelModulus).2
    exact (prime_coprime_210 hp h7).symm
  have hrlt : p % wheelModulus < wheelModulus :=
    Nat.mod_lt _ (by norm_num [wheelModulus])
  have hresrank : residueRank (p % wheelModulus) < 48 :=
    (wheel_residue_characterization _ hrlt).2 hcop
  obtain ⟨i, hiarr, hirank⟩ := residueRank_mem_index hrlt hresrank
  have harr : wheelResidues[i.1]! = p % wheelModulus := hiarr
  refine ⟨p / wheelModulus, i.1, i.2, ?_⟩
  have hrepr : p = p % wheelModulus + wheelModulus * (p / wheelModulus) :=
    (Nat.mod_add_div p wheelModulus).symm
  rw [harr]
  norm_num [wheelModulus] at hrepr ⊢
  omega

theorem semanticScanResidues_contains_coordinate
    {lo hi block k p : ℕ} (hk48 : k < 48)
    (hpeq : p = block * wheelModulus + wheelResidues[k]!)
    (hp_lo : lo ≤ p) (hp_hi : p < hi) (hp7 : 7 < p)
    (hpprime : Nat.Prime p) :
    ∀ residue, residue ≤ k →
      p ∈ semanticScanResidues lo hi block residue := by
  intro residue hkres
  induction hd : 48 - residue using Nat.strong_induction_on
      generalizing residue with
  | h d ih =>
      have hresidue : residue < 48 := lt_of_le_of_lt hkres hk48
      unfold semanticScanResidues
      split
      · let n := block * wheelModulus + wheelResidues[residue]!
        by_cases hsame : residue = k
        · subst k
          have hp_eq : p = n := by simpa [n] using hpeq
          have hcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n := by
            dsimp [n]
            exact ⟨by simpa [hpeq] using hp_lo,
              by simpa [hpeq] using hp_hi,
              by simpa [hpeq] using hp7,
              by simpa [hpeq] using hpprime⟩
          rw [hp_eq]
          dsimp [n] at hcond ⊢
          rw [if_pos hcond]
          simp
        · have hlt : residue < k := by omega
          have htail := ih (48 - (residue + 1)) (by omega)
            (residue + 1) (by omega) (by rfl)
          by_cases hcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n
          · dsimp [n] at hcond
            rw [if_pos hcond]
            exact List.mem_cons_of_mem n htail
          · dsimp [n] at hcond
            rw [if_neg hcond]
            exact htail
      · omega

theorem semanticScanBlocks_contains_coordinate
    {lo hi start block k p : ℕ}
    (hstart : start ≤ block)
    (hblock : block < (hi + wheelModulus - 1) / wheelModulus)
    (hk48 : k < 48)
    (hpeq : p = block * wheelModulus + wheelResidues[k]!)
    (hp_lo : lo ≤ p) (hp_hi : p < hi) (hp7 : 7 < p)
    (hpprime : Nat.Prime p) :
    p ∈ semanticScanBlocks lo hi start := by
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  induction hd : lastBlock - start using Nat.strong_induction_on
      generalizing start with
  | h d ih =>
      rw [semanticScanBlocks]
      split
      · have hstartlast : start < lastBlock := by assumption
        by_cases hsame : start = block
        · subst block
          apply List.mem_append.mpr
          left
          exact semanticScanResidues_contains_coordinate hk48 hpeq hp_lo hp_hi hp7
            hpprime 0 (by omega)
        · have hstartblock : start < block := by omega
          apply List.mem_append.mpr
          right
          exact ih (lastBlock - (start + 1)) (by omega)
            (start := start + 1) (by omega) (by rfl)
      · omega

theorem semanticSegmentPrimes_spec {lo hi : ℕ} (hlohi : lo ≤ hi) :
    LocalPrimeStreamSpec lo hi (semanticSegmentPrimes lo hi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact semanticSmallPrimes_spec lo hi p hp
    · have hcoord := semanticScanBlocks_mem_coordinate
        (lo := lo) (hi := hi) (block := lo / wheelModulus) p hp
      rcases hcoord with ⟨block, k, hblock, hlast, hk48, hpeq,
        hp_lo, hp_hi, hp7, hpprime⟩
      exact ⟨hp_lo, hp_hi, hpprime⟩
  · intro p hp_lo hp_hi hpprime
    by_cases hp7 : p ≤ 7
    · have hpconst : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        have hpos := hpprime.two_le
        interval_cases p <;> norm_num at hpprime <;> simp
      rcases hpconst with rfl | rfl | rfl | rfl <;>
        simp [semanticSegmentPrimes, semanticSmallPrimes, hp_lo, hp_hi]
    · have hp7' : 7 < p := by omega
      obtain ⟨block, k, hk48, hpeq⟩ := prime_wheel_coordinate hpprime hp7'
      have hblocklo : lo / wheelModulus ≤ block := by
        have hdiv : lo / wheelModulus ≤ p / wheelModulus :=
          Nat.div_le_div_right hp_lo
        have hreslt : wheelResidues[k]! < wheelModulus :=
          wheelResidue_lt ⟨k, hk48⟩
        have hpdiv : p / wheelModulus = block := by
          rw [hpeq]
          norm_num [wheelModulus] at hreslt ⊢
          omega
        rw [hpdiv] at hdiv
        exact hdiv
      have hblockhi : block < (hi + wheelModulus - 1) / wheelModulus := by
        have hblockmul : block * wheelModulus < hi := by omega
        rw [Nat.lt_div_iff_mul_lt (by norm_num [wheelModulus])]
        norm_num [wheelModulus] at hblockmul ⊢
        omega
      have hmem := semanticScanBlocks_contains_coordinate hblocklo hblockhi
        hk48 hpeq hp_lo hp_hi hp7' hpprime
      exact List.mem_append.mpr (Or.inr hmem)
  · unfold semanticSegmentPrimes
    rw [List.pairwise_append]
    refine ⟨semanticSmallPrimes_pairwise lo hi,
      semanticScanBlocks_pairwise, ?_⟩
    intro p hp q hq
    have hpsmall := semanticSmallPrimes_spec lo hi p hp
    have hqcoord := semanticScanBlocks_mem_coordinate
      (lo := lo) (hi := hi) (block := lo / wheelModulus) q hq
    rcases hpsmall with ⟨hplo, hphi, hpprime⟩
    rcases hqcoord with ⟨b, k, hblock, hlast, hk48, hqeq,
      hqlo, hqhi, hq7, hqprime⟩
    have hp_le7 : p ≤ 7 := by
      simp [semanticSmallPrimes] at hp
      omega
    omega

theorem semanticRunPrimes_spec {lo hi : ℕ} (hlohi : lo ≤ hi) :
    LocalPrimeStreamSpec lo hi (semanticRunPrimes lo hi) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo with
  | h d ih =>
      unfold semanticRunPrimes
      split
      · have hlt : lo < hi := by assumption
        let segmentHi := min hi (lo + sieveSpan)
        have hloseg : lo ≤ segmentHi := by
          dsimp [segmentHi]
          omega
        have hseghi : segmentHi ≤ hi := min_le_left _ _
        have hseglt : lo < segmentHi := by
          dsimp [segmentHi]
          rw [Nat.lt_min]
          exact ⟨hlt, by norm_num [sieveSpan]⟩
        have hseg := semanticSegmentPrimes_spec (lo := lo) (hi := segmentHi)
          (by omega)
        have htail := ih (hi - segmentHi) (by omega) (lo := segmentHi)
          (by omega) (by rfl)
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · have hpspec := hseg.1 p hp
            exact ⟨hpspec.1, by omega, hpspec.2.2⟩
          · have hptail := htail.1 p hp
            exact ⟨by omega, hptail.2.1, hptail.2.2⟩
        · intro p hp_lo hp_hi hpprime
          by_cases hple : p < segmentHi
          · exact List.mem_append.mpr
              (Or.inl (hseg.2.1 p hp_lo (by omega) hpprime))
          · have hptail := htail.2.1 p (by omega) hp_hi hpprime
            exact List.mem_append.mpr (Or.inr hptail)
        · apply List.pairwise_append.mpr
          refine ⟨hseg.2.2, htail.2.2, ?_⟩
          intro p hp q hq
          have hpp := hseg.1 p hp
          have hqq := htail.1 q hq
          omega
      · have heq : hi = lo := by omega
        subst hi
        refine ⟨by simp, ?_, by simp⟩
        intro p hlo hhi hprime
        omega

theorem startChunkLeafWithPairs_pairs (data : ChunkData)
    (pairs : PairScanState) (leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startChunkLeafWithPairs data pairs leafIndex analyticIndex prefixBefore results).pairs =
      pairs := by
  simp only [startChunkLeafWithPairs]
  split <;> rfl

theorem recordEvent_pairs (data : ChunkData) (state : ChunkScanState)
    (event prefixBefore fuel : ℕ) :
    (recordEvent data state event prefixBefore fuel).pairs = state.pairs := by
  induction fuel generalizing state with
  | zero => simp [recordEvent]
  | succ fuel ih =>
      rw [recordEvent]
      split
      · omega
      · split
        · have hstart := startChunkLeafWithPairs_pairs data state.pairs
            (state.leafIndex + 1) state.analyticIndex prefixBefore
            (state.results.push state.current)
          have hrec := ih
            (startChunkLeafWithPairs data state.pairs
              (state.leafIndex + 1) state.analyticIndex prefixBefore
              (state.results.push state.current))
          exact hrec.trans hstart
        · split <;> rfl

theorem consumePrime_pairs (data : ChunkData) (state : ChunkScanState)
    (p : ℕ) :
    (consumePrime data state p).pairs =
      (pushPrimeWithEventBefore data.ownedHi state.pairs p).1 := by
  cases h : pushPrimeWithEventBefore data.ownedHi state.pairs p with
  | mk pairs event? =>
      simp only [consumePrime, h]
      cases event? with
      | none => rfl
      | some event =>
          simpa using recordEvent_pairs data
            { pairs := pairs
              leafIndex := state.leafIndex
              analyticIndex := state.analyticIndex
              current := state.current
              currentSlope := state.currentSlope
              results := state.results }
            event state.pairs.eventCount data.leaves.size

theorem scanResidues_pairs_local
    {data : ChunkData} {lo hi block residue : ℕ} {flags : ByteArray}
    (hcorrect : PrimeFlagsCorrect lo hi flags) :
    ∀ state, (scanResidues data lo hi flags block residue state).pairs =
      localPushPrimes data.ownedHi state.pairs
        (semanticScanResidues lo hi block residue) := by
  induction hd : 48 - residue using Nat.strong_induction_on
      generalizing residue with
  | h d ih =>
      intro state
      unfold scanResidues semanticScanResidues
      split
      · have hresidue : residue < 48 := by assumption
        let n := block * wheelModulus + wheelResidues[residue]!
        have htail (s : ChunkScanState) := ih (48 - (residue + 1)) (by omega)
          (residue := residue + 1) (by rfl) s
        by_cases hcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧
            flagValue flags (localSlot lo n) = 1
        · have hnrep : represented n := by
            exact wheel_candidate_represented hresidue hcond.1 hcond.2.1
              hcond.2.2.1
          have hflagiff : flagValue flags (localSlot lo n) = 1 ↔
              Nat.Prime n := by
            simpa [flaggedPrime, hnrep.2] using
              hcorrect n hcond.1 hcond.2.1 hnrep
          have hprime : Nat.Prime n := hflagiff.mp hcond.2.2.2
          have hsemcond : lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n :=
            ⟨hcond.1, hcond.2.1, hcond.2.2.1, hprime⟩
          dsimp [n] at hcond hsemcond ⊢
          rw [if_pos hcond, if_pos hsemcond]
          rw [htail (consumePrime data state n)]
          rw [consumePrime_pairs]
          rfl
        · have hnot : ¬ (lo ≤ n ∧ n < hi ∧ 7 < n ∧ Nat.Prime n) := by
            intro hprime
            have hnrep : represented n := by
              exact wheel_candidate_represented hresidue hprime.1 hprime.2.1
                hprime.2.2.1
            have hflagiff : flagValue flags (localSlot lo n) = 1 ↔
                Nat.Prime n := by
              simpa [flaggedPrime, hnrep.2] using
                hcorrect n hprime.1 hprime.2.1 hnrep
            exact hcond ⟨hprime.1, hprime.2.1, hprime.2.2.1,
              hflagiff.mpr hprime.2.2.2⟩
          dsimp [n] at hcond hnot ⊢
          rw [if_neg hcond, if_neg hnot]
          exact htail state
      · rfl

theorem scanWheelBlocks_pairs_local
    {data : ChunkData} {lo hi block : ℕ} {flags : ByteArray}
    (hcorrect : PrimeFlagsCorrect lo hi flags) :
    ∀ state, (scanWheelBlocks data lo hi flags block state).pairs =
      localPushPrimes data.ownedHi state.pairs
        (semanticScanBlocks lo hi block) := by
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  induction hd : lastBlock - block using Nat.strong_induction_on
      generalizing block with
  | h d ih =>
      intro state
      rw [scanWheelBlocks, semanticScanBlocks]
      split
      · have hblock : block < lastBlock := by assumption
        have hres := scanResidues_pairs_local (data := data) (lo := lo) (hi := hi)
          (block := block) (residue := 0) hcorrect state
        have htail := ih (lastBlock - (block + 1)) (by omega)
          (block := block + 1)
          (by rfl) (scanResidues data lo hi flags block 0 state)
        rw [hres] at htail
        rw [localPushPrimes_append] at htail
        simpa using htail
      · rfl

theorem scanSmallPrimes_pairs_local (data : ChunkData) (lo hi : ℕ)
    (state : ChunkScanState) :
    (scanSmallPrimes data lo hi state).pairs =
      localPushPrimes data.ownedHi state.pairs (semanticSmallPrimes lo hi) := by
  have hfold : ∀ (xs : List ℕ) (s : ChunkScanState),
      (xs.foldl
        (fun s p => if lo ≤ p ∧ p < hi then consumePrime data s p else s) s).pairs =
        localPushPrimes data.ownedHi s.pairs
          (xs.filter (fun p => decide (lo ≤ p ∧ p < hi))) := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons p ps ih =>
        intro s
        simp only [List.foldl, List.filter]
        by_cases h : lo ≤ p ∧ p < hi
        · have hnext := ih (consumePrime data s p)
          rw [consumePrime_pairs] at hnext
          simpa [h, localPushPrimes] using hnext
        · have hnext := ih s
          simpa [h] using hnext
  simpa [scanSmallPrimes, semanticSmallPrimes] using
    hfold [2, 3, 5, 7] state

theorem scanSegment_pairs_local
    {data : ChunkData} {lo hi : ℕ} {flags : ByteArray}
    (hcorrect : PrimeFlagsCorrect lo hi flags) (state : ChunkScanState) :
    (scanSegment data lo hi flags state).pairs =
      localPushPrimes data.ownedHi state.pairs
        (semanticSegmentPrimes lo hi) := by
  unfold scanSegment
  have hsmall := scanSmallPrimes_pairs_local data lo hi state
  have hblocks := scanWheelBlocks_pairs_local (data := data) (lo := lo) (hi := hi)
    (block := lo / wheelModulus) hcorrect
      (scanSmallPrimes data lo hi state)
  rw [hsmall] at hblocks
  rw [hblocks]
  simpa [semanticSegmentPrimes] using
    (localPushPrimes_append data.ownedHi state.pairs
      (semanticSmallPrimes lo hi)
      (semanticScanBlocks lo hi (lo / wheelModulus)))

theorem finish_pairs (data : ChunkData) (state : ChunkScanState) (fuel : ℕ) :
    (finishAux data state fuel).pairs = state.pairs := by
  induction fuel generalizing state with
  | zero => simp [finishAux]
  | succ fuel ih =>
      rw [finishAux]
      split
      · omega
      · split
        · have hrec := ih
            (startChunkLeafWithPairs data state.pairs
              (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
              (state.results.push state.current))
          exact hrec.trans (startChunkLeafWithPairs_pairs data state.pairs
            (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
            (state.results.push state.current))
        · rfl

theorem finish_pairs_final (data : ChunkData) (state : ChunkScanState) :
    (finish data state).pairs = state.pairs := by
  exact finish_pairs data state data.leaves.size

theorem initialScanState_pairs (data : ChunkData) :
    (initialScanState data).pairs = emptyPairScanState := by
  simp only [initialScanState, startChunkLeafWithPairs]
  split <;> rfl

theorem runSegments_pairs_local {lo hi : ℕ}
    (hlohi : lo ≤ hi) (hupper : hi ≤ candidateUpper + 1)
    (data : ChunkData) (state : StrikeState) (scan : ChunkScanState)
    (segments : ℕ)
    (hstate : AllWheelCursorValid lo state.cursors)
    (hfamily : CursorFamilyFor (executableBasePrimesBelow basePrimeLimit)
      state.cursors) :
    (runSegments data lo hi state scan segments).scan.pairs =
      localPushPrimes data.ownedHi scan.pairs (semanticRunPrimes lo hi) := by
  induction hd : hi - lo using Nat.strong_induction_on
      generalizing lo state scan segments with
  | h d ih =>
      unfold runSegments semanticRunPrimes
      split
      · have hlt : lo < hi := by assumption
        let segmentHi := min hi (lo + sieveSpan)
        have hloseg : lo ≤ segmentHi := by
          dsimp [segmentHi]
          omega
        have hseghi : segmentHi ≤ hi := min_le_left _ _
        have hseglt : lo < segmentHi := by
          dsimp [segmentHi]
          rw [Nat.lt_min]
          exact ⟨hlt, by norm_num [sieveSpan]⟩
        have hflags := sieveSupersegment_flags_correct (lo := lo)
          (hi := segmentHi) (by omega) (by omega) state hstate hfamily
        have hscan := scanSegment_pairs_local (data := data)
          (lo := lo) (hi := segmentHi)
          (flags := (sieveSupersegment lo segmentHi state).flags)
          hflags scan
        have hnextstate := sieveSupersegment_wheel_valid
          (lo := lo) (hi := segmentHi) (by omega) state hstate
        have hnextfamily := sieveSupersegment_family
          (lo := lo) (hi := segmentHi)
          (executableBasePrimesBelow basePrimeLimit) state hfamily
        have htail := ih (hi - segmentHi) (by omega)
          (lo := segmentHi) (by omega)
          (state := (sieveSupersegment lo segmentHi state).nextState)
          (scan := scanSegment data lo segmentHi
            (sieveSupersegment lo segmentHi state).flags scan)
          (segments := segments + 1) hnextstate hnextfamily (by rfl)
        rw [hscan] at htail
        rw [localPushPrimes_append] at htail
        simpa [segmentHi] using htail
      · rw [finish_pairs_final]
        rfl

theorem runChunk_local_pair_semantic (data : ChunkData)
    (howned : data.ownedLo ≤ data.ownedHi)
    (hscan : data.ownedHi ≤ data.scanHi)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    LocalPairStateSemantic data.ownedLo data.ownedHi
      (runChunk data).scan.pairs
      (semanticRunPrimes data.ownedLo data.scanHi) := by
  have hstate := initialChunk_all_wheel_valid data.ownedLo
  have hfamily := initialChunk_cursor_family data.ownedLo
  have hrun := runSegments_pairs_local (lo := data.ownedLo)
    (hi := data.scanHi) (by omega) hbound data
    (initialChunkStrikeState data.ownedLo) (initialScanState data) 0
    hstate hfamily
  have hstream := semanticRunPrimes_spec
    (lo := data.ownedLo) (hi := data.scanHi) (by omega)
  have hsem := localPush_semantic
    (lo := data.ownedLo) (ownedHi := data.ownedHi)
    (scanHi := data.scanHi)
    (semanticRunPrimes data.ownedLo data.scanHi) hscan hstream
  unfold runChunk
  rw [hrun]
  rw [initialScanState_pairs]
  exact hsem

end Gap6.Chunked
