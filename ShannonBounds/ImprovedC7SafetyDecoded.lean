/- Generated safe-state decoding, kept separate from the MDD weight check. -/
import ShannonBounds.MDDCertificate
import ShannonBounds.ImprovedC7Blob

namespace ShannonBounds
namespace ImprovedC7SafetyDecoded

open MDDCertificate

def safety : Safety :=
  decodeSafety
    (decodeBase64 ImprovedC7Blob.safeBase64)
    (decodeBase64 ImprovedC7Blob.transitionsBase64)

end ImprovedC7SafetyDecoded
end ShannonBounds
