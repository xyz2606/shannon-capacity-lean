import ShannonBounds.ImprovedC7MDDDecoded
import ShannonBounds.RefinedC7Data

namespace ShannonBounds
namespace ImprovedC7MDDCheck

open MDDCertificate RefinedC7Data ImprovedC7MDDDecoded

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def strongExactWeight : Nat :=
  74690243044356741976368805426708080241846359544990263395003254321783358028629960695228406307759428738375010943873

theorem check : mddCheckB baseWeight strongExactWeight mdd = true := by
  native_decide

end ImprovedC7MDDCheck
end ShannonBounds
