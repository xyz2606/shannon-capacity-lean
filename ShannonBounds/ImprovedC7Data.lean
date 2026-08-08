/- This file is generated from the independently reconstructed 220-dimensional certificate. -/
import ShannonBounds.ImprovedC7MDDCheck
import ShannonBounds.ImprovedC7SafeCheck
import ShannonBounds.RefinedC7Data

namespace ShannonBounds
namespace ImprovedC7Data

open MDDCertificate RefinedC7Data

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option synthInstance.maxHeartbeats 4000000

/-- Exact weighted size of the stronger reconstructed code. -/
def strongExactWeight : Nat :=
  74690243044356741976368805426708080241846359544990263395003254321783358028629960695228406307759428738375010943873

/-- Exact weighted size whose 220th root is the decimal requested by the user. -/
def requestedExactWeight : Nat :=
  74690243044356720351297200628617022630883152295519241696819854997295857283950195080721042961593129116679131300737

abbrev mdd : MDD := ImprovedC7MDDDecoded.mdd
abbrev safety : Safety := ImprovedC7SafetyDecoded.safety

/-- The whole MDD, weight, reachability, and symmetry certificate passes the
small generic checker. -/
theorem mddCertificateCheck :
    mddCheckB baseWeight strongExactWeight mdd = true :=
  ImprovedC7MDDCheck.check

theorem safeCertificateCheck : safeCheckB baseCan mdd safety = true :=
  ImprovedC7SafeCheck.check

theorem requested_le_strong : requestedExactWeight ≤ strongExactWeight := by
  native_decide

end ImprovedC7Data
end ShannonBounds
