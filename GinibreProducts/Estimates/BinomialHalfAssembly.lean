import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
An elementary estimate used to assemble the two central binomial atoms,
paired masses on either side, and the remaining tails.  All input bounds
are explicit.  It is independent of the probability representation.
-/

set_option autoImplicit false

namespace GinibreProducts

/-- If a probability distribution has two equal central atoms, paired
left/right window masses, and two nonnegative tails, its lower CDF differs
from one half by at most the central mass plus half the pairing and tail
errors. -/
lemma half_error_of_paired_mass
    {cdf center left right lowerTail upperTail pairError tailError : ℝ}
    (hcenter : 0 ≤ center)
    (hlowerTail : 0 ≤ lowerTail) (hupperTail : 0 ≤ upperTail)
    (hnormalization :
      1 = 2 * center + left + right + lowerTail + upperTail)
    (hcdf : cdf = left + lowerTail)
    (hpair : |left - right| ≤ pairError)
    (htail : lowerTail + upperTail ≤ tailError) :
    |cdf - 1 / 2| ≤ center + pairError / 2 + tailError / 2 := by
  rcases abs_le.mp hpair with ⟨hpairLeft, hpairRight⟩
  apply abs_le.mpr
  constructor <;> linarith

end GinibreProducts
