import GaussPackets
namespace MinkowskiCF.Certified
def v999424x999936 : ℕ := 0x1d462398ad43d093f2abc939d9c851cd21a37a3ce312e6111d01dd7d31533f55cca6bac5914cbafdb07ac7da58bbc1060174bb10109cddb7b7ef7b5989395dd8b3ab2db8d00d2082d526ae30d8fe4365fda744402b56bc8593797e2bfab3689368eb2a82a7825a1c3af2a8e34a9fc34d53dd545bd8b9fbdff1336
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert999424x999936 : Packet 980 v999424x999936 512:=leaf (h:=256) (by decide +kernel)
def v999936x1000252 : ℕ := 0x11087e8d6d673e9855c23cf9ee6d7eee1343b17f4c276ea3b37dc227386ee76e6bff8a5e624336f147ac5dd5c93e058a2ddee4174ee5a7038e1876aa37328561a777901e33ffecb1091454fc434c99ee26b86
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert999936x1000252 : Packet 659 v999936x1000252 316:=leaf (h:=158) (by decide +kernel)
def v999424x1000252 : ℕ := v999424x999936*2^659+v999936x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert999424x1000252 : Packet 1639 v999424x1000252 828:=join cert999424x999936 cert999936x1000252 (by decide +kernel)
end MinkowskiCF.Certified
