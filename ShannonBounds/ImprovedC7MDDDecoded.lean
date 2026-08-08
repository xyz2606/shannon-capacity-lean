/- Generated MDD decoding, kept separate from the much larger safety table. -/
import ShannonBounds.MDDCertificate
import ShannonBounds.ImprovedC7Blob

namespace ShannonBounds
namespace ImprovedC7MDDDecoded

open MDDCertificate

def mdd : MDD :=
  decodeMDD (decodeBase64 ImprovedC7Blob.mddBase64)

end ImprovedC7MDDDecoded
end ShannonBounds
