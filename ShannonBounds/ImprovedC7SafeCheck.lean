import ShannonBounds.ImprovedC7MDDDecoded
import ShannonBounds.ImprovedC7SafetyDecoded
import ShannonBounds.RefinedC7Data

namespace ShannonBounds
namespace ImprovedC7SafeCheck

open MDDCertificate RefinedC7Data ImprovedC7MDDDecoded ImprovedC7SafetyDecoded

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem check : safeCheckB baseCan mdd safety = true := by
  native_decide

end ImprovedC7SafeCheck
end ShannonBounds
