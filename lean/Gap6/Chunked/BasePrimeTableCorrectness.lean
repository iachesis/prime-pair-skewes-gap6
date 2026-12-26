import Gap6.PairSieve
import Gap6.Execution.BasePrimeTable

namespace Gap6.Execution

/-! One reusable, explicitly native boundary for UNTRUSTED generated data.
    The semantic target is the same ordered range/filter Nat.Prime list used
    by the sieve. No hash, generator output or external prime fact
    is used as a premise. This module is not in the native kernel. -/

theorem basePrimeTable_eq_executable :
    basePrimeTable = executableBasePrimesBelow basePrimeLimit := by
  native_decide

#print axioms basePrimeTable_eq_executable

end Gap6.Execution
