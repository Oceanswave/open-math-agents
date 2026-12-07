import SieveFour
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
def rs17 : List ℕ := [399, 4514, 1022, 3891]
theorem rr17 : Covers (17^3) rs17 := by
  have h := PowerfulCRT.primeCube (p:=17) (by norm_num) (by decide) (399 : ZMod (17^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (399 : ZMod (17^3))=rs17 by decide +kernel) ▸ h
def rs41 : List ℕ := [22629, 46292, 42859, 26062]
theorem rr41 : Covers (41^3) rs41 := by
  have h := PowerfulCRT.primeCube (p:=41) (by norm_num) (by decide) (22629 : ZMod (41^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (22629 : ZMod (41^3))=rs41 by decide +kernel) ▸ h
def rs73 : List ℕ := [78453, 310564, 91625, 297392]
theorem rr73 : Covers (73^3) rs73 := by
  have h := PowerfulCRT.primeCube (p:=73) (by norm_num) (by decide) (78453 : ZMod (73^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (78453 : ZMod (73^3))=rs73 by decide +kernel) ▸ h
def rs89 : List ℕ := [40750, 664219, 434728, 270241]
theorem rr89 : Covers (89^3) rs89 := by
  have h := PowerfulCRT.primeCube (p:=89) (by norm_num) (by decide) (40750 : ZMod (89^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (40750 : ZMod (89^3))=rs89 by decide +kernel) ▸ h
def rs97 : List ℕ := [341293, 571380, 520729, 391944]
theorem rr97 : Covers (97^3) rs97 := by
  have h := PowerfulCRT.primeCube (p:=97) (by norm_num) (by decide) (341293 : ZMod (97^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (341293 : ZMod (97^3))=rs97 by decide +kernel) ▸ h
def rs113 : List ℕ := [576595, 866302, 823562, 619335]
theorem rr113 : Covers (113^3) rs113 := by
  have h := PowerfulCRT.primeCube (p:=113) (by norm_num) (by decide) (576595 : ZMod (113^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (576595 : ZMod (113^3))=rs113 by decide +kernel) ▸ h
def rs137 : List ℕ := [578698, 1992655, 913831, 1657522]
theorem rr137 : Covers (137^3) rs137 := by
  have h := PowerfulCRT.primeCube (p:=137) (by norm_num) (by decide) (578698 : ZMod (137^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (578698 : ZMod (137^3))=rs137 by decide +kernel) ▸ h
def rs193 : List ℕ := [1048998, 6140059, 5032466, 2156591]
theorem rr193 : Covers (193^3) rs193 := by
  have h := PowerfulCRT.primeCube (p:=193) (by norm_num) (by decide) (1048998 : ZMod (193^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1048998 : ZMod (193^3))=rs193 by decide +kernel) ▸ h
def rs233 : List ℕ := [1620736, 11028601, 9388172, 3261165]
theorem rr233 : Covers (233^3) rs233 := by
  have h := PowerfulCRT.primeCube (p:=233) (by norm_num) (by decide) (1620736 : ZMod (233^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1620736 : ZMod (233^3))=rs233 by decide +kernel) ▸ h
def rs241 : List ℕ := [470221, 13527300, 3493062, 10504459]
theorem rr241 : Covers (241^3) rs241 := by
  have h := PowerfulCRT.primeCube (p:=241) (by norm_num) (by decide) (470221 : ZMod (241^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (470221 : ZMod (241^3))=rs241 by decide +kernel) ▸ h
def rs257 : List ℕ := [2786458, 14188135, 6407014, 10567579]
theorem rr257 : Covers (257^3) rs257 := by
  have h := PowerfulCRT.primeCube (p:=257) (by norm_num) (by decide) (2786458 : ZMod (257^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2786458 : ZMod (257^3))=rs257 by decide +kernel) ▸ h
def rs281 : List ℕ := [1340430, 20847611, 18216017, 3972024]
theorem rr281 : Covers (281^3) rs281 := by
  have h := PowerfulCRT.primeCube (p:=281) (by norm_num) (by decide) (1340430 : ZMod (281^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1340430 : ZMod (281^3))=rs281 by decide +kernel) ▸ h
def rs313 : List ℕ := [11806052, 18858245, 13039705, 17624592]
theorem rr313 : Covers (313^3) rs313 := by
  have h := PowerfulCRT.primeCube (p:=313) (by norm_num) (by decide) (11806052 : ZMod (313^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (11806052 : ZMod (313^3))=rs313 by decide +kernel) ▸ h
def rs337 : List ℕ := [2293200, 35979553, 29894822, 8377931]
theorem rr337 : Covers (337^3) rs337 := by
  have h := PowerfulCRT.primeCube (p:=337) (by norm_num) (by decide) (2293200 : ZMod (337^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2293200 : ZMod (337^3))=rs337 by decide +kernel) ▸ h
def rs353 : List ℕ := [3907241, 40079736, 31706530, 12280447]
theorem rr353 : Covers (353^3) rs353 := by
  have h := PowerfulCRT.primeCube (p:=353) (by norm_num) (by decide) (3907241 : ZMod (353^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (3907241 : ZMod (353^3))=rs353 by decide +kernel) ▸ h
def rs401 : List ℕ := [1622749, 62858452, 26630365, 37850836]
theorem rr401 : Covers (401^3) rs401 := by
  have h := PowerfulCRT.primeCube (p:=401) (by norm_num) (by decide) (1622749 : ZMod (401^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (1622749 : ZMod (401^3))=rs401 by decide +kernel) ▸ h
def rs409 : List ℕ := [4229909, 64188020, 61375292, 7042637]
theorem rr409 : Covers (409^3) rs409 := by
  have h := PowerfulCRT.primeCube (p:=409) (by norm_num) (by decide) (4229909 : ZMod (409^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (4229909 : ZMod (409^3))=rs409 by decide +kernel) ▸ h
def rs433 : List ℕ := [30967875, 50214862, 37219735, 43963002]
theorem rr433 : Covers (433^3) rs433 := by
  have h := PowerfulCRT.primeCube (p:=433) (by norm_num) (by decide) (30967875 : ZMod (433^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (30967875 : ZMod (433^3))=rs433 by decide +kernel) ▸ h
def rs449 : List ℕ := [5424277, 85094572, 25792683, 64726166]
theorem rr449 : Covers (449^3) rs449 := by
  have h := PowerfulCRT.primeCube (p:=449) (by norm_num) (by decide) (5424277 : ZMod (449^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (5424277 : ZMod (449^3))=rs449 by decide +kernel) ▸ h
def rs457 : List ℕ := [30275086, 65168907, 50823257, 44620736]
theorem rr457 : Covers (457^3) rs457 := by
  have h := PowerfulCRT.primeCube (p:=457) (by norm_num) (by decide) (30275086 : ZMod (457^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (30275086 : ZMod (457^3))=rs457 by decide +kernel) ▸ h
def rs521 : List ℕ := [7970573, 133450188, 25215922, 116204839]
theorem rr521 : Covers (521^3) rs521 := by
  have h := PowerfulCRT.primeCube (p:=521) (by norm_num) (by decide) (7970573 : ZMod (521^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (7970573 : ZMod (521^3))=rs521 by decide +kernel) ▸ h
def rs569 : List ℕ := [9022709, 175197300, 117638182, 66581827]
theorem rr569 : Covers (569^3) rs569 := by
  have h := PowerfulCRT.primeCube (p:=569) (by norm_num) (by decide) (9022709 : ZMod (569^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (9022709 : ZMod (569^3))=rs569 by decide +kernel) ▸ h
def rs577 : List ℕ := [41787885, 150312148, 94047963, 98052070]
theorem rr577 : Covers (577^3) rs577 := by
  have h := PowerfulCRT.primeCube (p:=577) (by norm_num) (by decide) (41787885 : ZMod (577^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (41787885 : ZMod (577^3))=rs577 by decide +kernel) ▸ h
def rs593 : List ℕ := [43158148, 165369709, 106115630, 102412227]
theorem rr593 : Covers (593^3) rs593 := by
  have h := PowerfulCRT.primeCube (p:=593) (by norm_num) (by decide) (43158148 : ZMod (593^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (43158148 : ZMod (593^3))=rs593 by decide +kernel) ▸ h
def rs601 : List ℕ := [35876153, 181205648, 125299322, 91782479]
theorem rr601 : Covers (601^3) rs601 := by
  have h := PowerfulCRT.primeCube (p:=601) (by norm_num) (by decide) (35876153 : ZMod (601^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (35876153 : ZMod (601^3))=rs601 by decide +kernel) ▸ h
def rs617 : List ℕ := [9929816, 224955297, 42299808, 192585305]
theorem rr617 : Covers (617^3) rs617 := by
  have h := PowerfulCRT.primeCube (p:=617) (by norm_num) (by decide) (9929816 : ZMod (617^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (9929816 : ZMod (617^3))=rs617 by decide +kernel) ▸ h
def rs641 : List ℕ := [114825217, 148549504, 128356660, 135018061]
theorem rr641 : Covers (641^3) rs641 := by
  have h := PowerfulCRT.primeCube (p:=641) (by norm_num) (by decide) (114825217 : ZMod (641^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (114825217 : ZMod (641^3))=rs641 by decide +kernel) ▸ h
def rs673 : List ℕ := [2986427, 301834790, 143276925, 161544292]
theorem rr673 : Covers (673^3) rs673 := by
  have h := PowerfulCRT.primeCube (p:=673) (by norm_num) (by decide) (2986427 : ZMod (673^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (2986427 : ZMod (673^3))=rs673 by decide +kernel) ▸ h
private theorem co697 : (17^3).Coprime (41^3) := by decide +kernel
def rs697 : List ℕ := combine (17^3) (41^3) co697 rs17 rs41
theorem rr697 : Covers (697^3) rs697 := PowerfulCRT.product (m:=17^3) (n:=41^3) (by decide) (by decide) co697 rr17 rr41
private theorem co50881 : (697^3).Coprime (73^3) := by decide +kernel
def rs50881 : List ℕ := combine (697^3) (73^3) co50881 rs697 rs73
theorem rr50881 : Covers (50881^3) rs50881 := PowerfulCRT.product (m:=697^3) (n:=73^3) (by decide) (by decide) co50881 rr697 rr73
private theorem co4528409 : (50881^3).Coprime (89^3) := by decide +kernel
def rs4528409 : List ℕ := combine (50881^3) (89^3) co4528409 rs50881 rs89
theorem rr4528409 : Covers (4528409^3) rs4528409 := PowerfulCRT.product (m:=50881^3) (n:=89^3) (by decide) (by decide) co4528409 rr50881 rr89
private theorem co4935457 : (50881^3).Coprime (97^3) := by decide +kernel
def rs4935457 : List ℕ := combine (50881^3) (97^3) co4935457 rs50881 rs97
theorem rr4935457 : Covers (4935457^3) rs4935457 := PowerfulCRT.product (m:=50881^3) (n:=97^3) (by decide) (by decide) co4935457 rr50881 rr97
private theorem co5749553 : (50881^3).Coprime (113^3) := by decide +kernel
def rs5749553 : List ℕ := combine (50881^3) (113^3) co5749553 rs50881 rs113
theorem rr5749553 : Covers (5749553^3) rs5749553 := PowerfulCRT.product (m:=50881^3) (n:=113^3) (by decide) (by decide) co5749553 rr50881 rr113
private theorem co6970697 : (50881^3).Coprime (137^3) := by decide +kernel
def rs6970697 : List ℕ := combine (50881^3) (137^3) co6970697 rs50881 rs137
theorem rr6970697 : Covers (6970697^3) rs6970697 := PowerfulCRT.product (m:=50881^3) (n:=137^3) (by decide) (by decide) co6970697 rr50881 rr137
private theorem co9820033 : (50881^3).Coprime (193^3) := by decide +kernel
def rs9820033 : List ℕ := combine (50881^3) (193^3) co9820033 rs50881 rs193
theorem rr9820033 : Covers (9820033^3) rs9820033 := PowerfulCRT.product (m:=50881^3) (n:=193^3) (by decide) (by decide) co9820033 rr50881 rr193
private theorem co11855273 : (50881^3).Coprime (233^3) := by decide +kernel
def rs11855273 : List ℕ := combine (50881^3) (233^3) co11855273 rs50881 rs233
theorem rr11855273 : Covers (11855273^3) rs11855273 := PowerfulCRT.product (m:=50881^3) (n:=233^3) (by decide) (by decide) co11855273 rr50881 rr233
private theorem co12262321 : (50881^3).Coprime (241^3) := by decide +kernel
def rs12262321 : List ℕ := combine (50881^3) (241^3) co12262321 rs50881 rs241
theorem rr12262321 : Covers (12262321^3) rs12262321 := PowerfulCRT.product (m:=50881^3) (n:=241^3) (by decide) (by decide) co12262321 rr50881 rr241
private theorem co13076417 : (50881^3).Coprime (257^3) := by decide +kernel
def rs13076417 : List ℕ := combine (50881^3) (257^3) co13076417 rs50881 rs257
theorem rr13076417 : Covers (13076417^3) rs13076417 := PowerfulCRT.product (m:=50881^3) (n:=257^3) (by decide) (by decide) co13076417 rr50881 rr257
private theorem co14297561 : (50881^3).Coprime (281^3) := by decide +kernel
def rs14297561 : List ℕ := combine (50881^3) (281^3) co14297561 rs50881 rs281
theorem rr14297561 : Covers (14297561^3) rs14297561 := PowerfulCRT.product (m:=50881^3) (n:=281^3) (by decide) (by decide) co14297561 rr50881 rr281
private theorem co15925753 : (50881^3).Coprime (313^3) := by decide +kernel
def rs15925753 : List ℕ := combine (50881^3) (313^3) co15925753 rs50881 rs313
theorem rr15925753 : Covers (15925753^3) rs15925753 := PowerfulCRT.product (m:=50881^3) (n:=313^3) (by decide) (by decide) co15925753 rr50881 rr313
private theorem co17146897 : (50881^3).Coprime (337^3) := by decide +kernel
def rs17146897 : List ℕ := combine (50881^3) (337^3) co17146897 rs50881 rs337
theorem rr17146897 : Covers (17146897^3) rs17146897 := PowerfulCRT.product (m:=50881^3) (n:=337^3) (by decide) (by decide) co17146897 rr50881 rr337
private theorem co17960993 : (50881^3).Coprime (353^3) := by decide +kernel
def rs17960993 : List ℕ := combine (50881^3) (353^3) co17960993 rs50881 rs353
theorem rr17960993 : Covers (17960993^3) rs17960993 := PowerfulCRT.product (m:=50881^3) (n:=353^3) (by decide) (by decide) co17960993 rr50881 rr353
private theorem co20403281 : (50881^3).Coprime (401^3) := by decide +kernel
def rs20403281 : List ℕ := combine (50881^3) (401^3) co20403281 rs50881 rs401
theorem rr20403281 : Covers (20403281^3) rs20403281 := PowerfulCRT.product (m:=50881^3) (n:=401^3) (by decide) (by decide) co20403281 rr50881 rr401
private theorem co20810329 : (50881^3).Coprime (409^3) := by decide +kernel
def rs20810329 : List ℕ := combine (50881^3) (409^3) co20810329 rs50881 rs409
theorem rr20810329 : Covers (20810329^3) rs20810329 := PowerfulCRT.product (m:=50881^3) (n:=409^3) (by decide) (by decide) co20810329 rr50881 rr409
private theorem co22031473 : (50881^3).Coprime (433^3) := by decide +kernel
def rs22031473 : List ℕ := combine (50881^3) (433^3) co22031473 rs50881 rs433
theorem rr22031473 : Covers (22031473^3) rs22031473 := PowerfulCRT.product (m:=50881^3) (n:=433^3) (by decide) (by decide) co22031473 rr50881 rr433
private theorem co22845569 : (50881^3).Coprime (449^3) := by decide +kernel
def rs22845569 : List ℕ := combine (50881^3) (449^3) co22845569 rs50881 rs449
theorem rr22845569 : Covers (22845569^3) rs22845569 := PowerfulCRT.product (m:=50881^3) (n:=449^3) (by decide) (by decide) co22845569 rr50881 rr449
private theorem co23252617 : (50881^3).Coprime (457^3) := by decide +kernel
def rs23252617 : List ℕ := combine (50881^3) (457^3) co23252617 rs50881 rs457
theorem rr23252617 : Covers (23252617^3) rs23252617 := PowerfulCRT.product (m:=50881^3) (n:=457^3) (by decide) (by decide) co23252617 rr50881 rr457
private theorem co26509001 : (50881^3).Coprime (521^3) := by decide +kernel
def rs26509001 : List ℕ := combine (50881^3) (521^3) co26509001 rs50881 rs521
theorem rr26509001 : Covers (26509001^3) rs26509001 := PowerfulCRT.product (m:=50881^3) (n:=521^3) (by decide) (by decide) co26509001 rr50881 rr521
private theorem co28951289 : (50881^3).Coprime (569^3) := by decide +kernel
def rs28951289 : List ℕ := combine (50881^3) (569^3) co28951289 rs50881 rs569
theorem rr28951289 : Covers (28951289^3) rs28951289 := PowerfulCRT.product (m:=50881^3) (n:=569^3) (by decide) (by decide) co28951289 rr50881 rr569
private theorem co29358337 : (50881^3).Coprime (577^3) := by decide +kernel
def rs29358337 : List ℕ := combine (50881^3) (577^3) co29358337 rs50881 rs577
theorem rr29358337 : Covers (29358337^3) rs29358337 := PowerfulCRT.product (m:=50881^3) (n:=577^3) (by decide) (by decide) co29358337 rr50881 rr577
private theorem co30172433 : (50881^3).Coprime (593^3) := by decide +kernel
def rs30172433 : List ℕ := combine (50881^3) (593^3) co30172433 rs50881 rs593
theorem rr30172433 : Covers (30172433^3) rs30172433 := PowerfulCRT.product (m:=50881^3) (n:=593^3) (by decide) (by decide) co30172433 rr50881 rr593
private theorem co30579481 : (50881^3).Coprime (601^3) := by decide +kernel
def rs30579481 : List ℕ := combine (50881^3) (601^3) co30579481 rs50881 rs601
theorem rr30579481 : Covers (30579481^3) rs30579481 := PowerfulCRT.product (m:=50881^3) (n:=601^3) (by decide) (by decide) co30579481 rr50881 rr601
private theorem co31393577 : (50881^3).Coprime (617^3) := by decide +kernel
def rs31393577 : List ℕ := combine (50881^3) (617^3) co31393577 rs50881 rs617
theorem rr31393577 : Covers (31393577^3) rs31393577 := PowerfulCRT.product (m:=50881^3) (n:=617^3) (by decide) (by decide) co31393577 rr50881 rr617
private theorem co32614721 : (50881^3).Coprime (641^3) := by decide +kernel
def rs32614721 : List ℕ := combine (50881^3) (641^3) co32614721 rs50881 rs641
theorem rr32614721 : Covers (32614721^3) rs32614721 := PowerfulCRT.product (m:=50881^3) (n:=641^3) (by decide) (by decide) co32614721 rr50881 rr641
private theorem co34242913 : (50881^3).Coprime (673^3) := by decide +kernel
def rs34242913 : List ℕ := combine (50881^3) (673^3) co34242913 rs50881 rs673
theorem rr34242913 : Covers (34242913^3) rs34242913 := PowerfulCRT.product (m:=50881^3) (n:=673^3) (by decide) (by decide) co34242913 rr50881 rr673
private theorem co62033 : (697^3).Coprime (89^3) := by decide +kernel
def rs62033 : List ℕ := combine (697^3) (89^3) co62033 rs697 rs89
theorem rr62033 : Covers (62033^3) rs62033 := PowerfulCRT.product (m:=697^3) (n:=89^3) (by decide) (by decide) co62033 rr697 rr89
private theorem co6017201 : (62033^3).Coprime (97^3) := by decide +kernel
def rs6017201 : List ℕ := combine (62033^3) (97^3) co6017201 rs62033 rs97
theorem rr6017201 : Covers (6017201^3) rs6017201 := PowerfulCRT.product (m:=62033^3) (n:=97^3) (by decide) (by decide) co6017201 rr62033 rr97
private theorem co7009729 : (62033^3).Coprime (113^3) := by decide +kernel
def rs7009729 : List ℕ := combine (62033^3) (113^3) co7009729 rs62033 rs113
theorem rr7009729 : Covers (7009729^3) rs7009729 := PowerfulCRT.product (m:=62033^3) (n:=113^3) (by decide) (by decide) co7009729 rr62033 rr113
private theorem co8498521 : (62033^3).Coprime (137^3) := by decide +kernel
def rs8498521 : List ℕ := combine (62033^3) (137^3) co8498521 rs62033 rs137
theorem rr8498521 : Covers (8498521^3) rs8498521 := PowerfulCRT.product (m:=62033^3) (n:=137^3) (by decide) (by decide) co8498521 rr62033 rr137
private theorem co11972369 : (62033^3).Coprime (193^3) := by decide +kernel
def rs11972369 : List ℕ := combine (62033^3) (193^3) co11972369 rs62033 rs193
theorem rr11972369 : Covers (11972369^3) rs11972369 := PowerfulCRT.product (m:=62033^3) (n:=193^3) (by decide) (by decide) co11972369 rr62033 rr193
private theorem co14453689 : (62033^3).Coprime (233^3) := by decide +kernel
def rs14453689 : List ℕ := combine (62033^3) (233^3) co14453689 rs62033 rs233
theorem rr14453689 : Covers (14453689^3) rs14453689 := PowerfulCRT.product (m:=62033^3) (n:=233^3) (by decide) (by decide) co14453689 rr62033 rr233
private theorem co14949953 : (62033^3).Coprime (241^3) := by decide +kernel
def rs14949953 : List ℕ := combine (62033^3) (241^3) co14949953 rs62033 rs241
theorem rr14949953 : Covers (14949953^3) rs14949953 := PowerfulCRT.product (m:=62033^3) (n:=241^3) (by decide) (by decide) co14949953 rr62033 rr241
private theorem co15942481 : (62033^3).Coprime (257^3) := by decide +kernel
def rs15942481 : List ℕ := combine (62033^3) (257^3) co15942481 rs62033 rs257
theorem rr15942481 : Covers (15942481^3) rs15942481 := PowerfulCRT.product (m:=62033^3) (n:=257^3) (by decide) (by decide) co15942481 rr62033 rr257
private theorem co17431273 : (62033^3).Coprime (281^3) := by decide +kernel
def rs17431273 : List ℕ := combine (62033^3) (281^3) co17431273 rs62033 rs281
theorem rr17431273 : Covers (17431273^3) rs17431273 := PowerfulCRT.product (m:=62033^3) (n:=281^3) (by decide) (by decide) co17431273 rr62033 rr281
private theorem co19416329 : (62033^3).Coprime (313^3) := by decide +kernel
def rs19416329 : List ℕ := combine (62033^3) (313^3) co19416329 rs62033 rs313
theorem rr19416329 : Covers (19416329^3) rs19416329 := PowerfulCRT.product (m:=62033^3) (n:=313^3) (by decide) (by decide) co19416329 rr62033 rr313
private theorem co20905121 : (62033^3).Coprime (337^3) := by decide +kernel
def rs20905121 : List ℕ := combine (62033^3) (337^3) co20905121 rs62033 rs337
theorem rr20905121 : Covers (20905121^3) rs20905121 := PowerfulCRT.product (m:=62033^3) (n:=337^3) (by decide) (by decide) co20905121 rr62033 rr337
private theorem co21897649 : (62033^3).Coprime (353^3) := by decide +kernel
def rs21897649 : List ℕ := combine (62033^3) (353^3) co21897649 rs62033 rs353
theorem rr21897649 : Covers (21897649^3) rs21897649 := PowerfulCRT.product (m:=62033^3) (n:=353^3) (by decide) (by decide) co21897649 rr62033 rr353
private theorem co24875233 : (62033^3).Coprime (401^3) := by decide +kernel
def rs24875233 : List ℕ := combine (62033^3) (401^3) co24875233 rs62033 rs401
theorem rr24875233 : Covers (24875233^3) rs24875233 := PowerfulCRT.product (m:=62033^3) (n:=401^3) (by decide) (by decide) co24875233 rr62033 rr401
private theorem co25371497 : (62033^3).Coprime (409^3) := by decide +kernel
def rs25371497 : List ℕ := combine (62033^3) (409^3) co25371497 rs62033 rs409
theorem rr25371497 : Covers (25371497^3) rs25371497 := PowerfulCRT.product (m:=62033^3) (n:=409^3) (by decide) (by decide) co25371497 rr62033 rr409
private theorem co26860289 : (62033^3).Coprime (433^3) := by decide +kernel
def rs26860289 : List ℕ := combine (62033^3) (433^3) co26860289 rs62033 rs433
theorem rr26860289 : Covers (26860289^3) rs26860289 := PowerfulCRT.product (m:=62033^3) (n:=433^3) (by decide) (by decide) co26860289 rr62033 rr433
private theorem co27852817 : (62033^3).Coprime (449^3) := by decide +kernel
def rs27852817 : List ℕ := combine (62033^3) (449^3) co27852817 rs62033 rs449
theorem rr27852817 : Covers (27852817^3) rs27852817 := PowerfulCRT.product (m:=62033^3) (n:=449^3) (by decide) (by decide) co27852817 rr62033 rr449
private theorem co28349081 : (62033^3).Coprime (457^3) := by decide +kernel
def rs28349081 : List ℕ := combine (62033^3) (457^3) co28349081 rs62033 rs457
theorem rr28349081 : Covers (28349081^3) rs28349081 := PowerfulCRT.product (m:=62033^3) (n:=457^3) (by decide) (by decide) co28349081 rr62033 rr457
private theorem co32319193 : (62033^3).Coprime (521^3) := by decide +kernel
def rs32319193 : List ℕ := combine (62033^3) (521^3) co32319193 rs62033 rs521
theorem rr32319193 : Covers (32319193^3) rs32319193 := PowerfulCRT.product (m:=62033^3) (n:=521^3) (by decide) (by decide) co32319193 rr62033 rr521
private theorem co35296777 : (62033^3).Coprime (569^3) := by decide +kernel
def rs35296777 : List ℕ := combine (62033^3) (569^3) co35296777 rs62033 rs569
theorem rr35296777 : Covers (35296777^3) rs35296777 := PowerfulCRT.product (m:=62033^3) (n:=569^3) (by decide) (by decide) co35296777 rr62033 rr569
private theorem co35793041 : (62033^3).Coprime (577^3) := by decide +kernel
def rs35793041 : List ℕ := combine (62033^3) (577^3) co35793041 rs62033 rs577
theorem rr35793041 : Covers (35793041^3) rs35793041 := PowerfulCRT.product (m:=62033^3) (n:=577^3) (by decide) (by decide) co35793041 rr62033 rr577
private theorem co36785569 : (62033^3).Coprime (593^3) := by decide +kernel
def rs36785569 : List ℕ := combine (62033^3) (593^3) co36785569 rs62033 rs593
theorem rr36785569 : Covers (36785569^3) rs36785569 := PowerfulCRT.product (m:=62033^3) (n:=593^3) (by decide) (by decide) co36785569 rr62033 rr593
private theorem co37281833 : (62033^3).Coprime (601^3) := by decide +kernel
def rs37281833 : List ℕ := combine (62033^3) (601^3) co37281833 rs62033 rs601
theorem rr37281833 : Covers (37281833^3) rs37281833 := PowerfulCRT.product (m:=62033^3) (n:=601^3) (by decide) (by decide) co37281833 rr62033 rr601
private theorem co38274361 : (62033^3).Coprime (617^3) := by decide +kernel
def rs38274361 : List ℕ := combine (62033^3) (617^3) co38274361 rs62033 rs617
theorem rr38274361 : Covers (38274361^3) rs38274361 := PowerfulCRT.product (m:=62033^3) (n:=617^3) (by decide) (by decide) co38274361 rr62033 rr617
private theorem co39763153 : (62033^3).Coprime (641^3) := by decide +kernel
def rs39763153 : List ℕ := combine (62033^3) (641^3) co39763153 rs62033 rs641
theorem rr39763153 : Covers (39763153^3) rs39763153 := PowerfulCRT.product (m:=62033^3) (n:=641^3) (by decide) (by decide) co39763153 rr62033 rr641
private theorem co41748209 : (62033^3).Coprime (673^3) := by decide +kernel
def rs41748209 : List ℕ := combine (62033^3) (673^3) co41748209 rs62033 rs673
theorem rr41748209 : Covers (41748209^3) rs41748209 := PowerfulCRT.product (m:=62033^3) (n:=673^3) (by decide) (by decide) co41748209 rr62033 rr673
private theorem co67609 : (697^3).Coprime (97^3) := by decide +kernel
def rs67609 : List ℕ := combine (697^3) (97^3) co67609 rs697 rs97
theorem rr67609 : Covers (67609^3) rs67609 := PowerfulCRT.product (m:=697^3) (n:=97^3) (by decide) (by decide) co67609 rr697 rr97
private theorem co7639817 : (67609^3).Coprime (113^3) := by decide +kernel
def rs7639817 : List ℕ := combine (67609^3) (113^3) co7639817 rs67609 rs113
theorem rr7639817 : Covers (7639817^3) rs7639817 := PowerfulCRT.product (m:=67609^3) (n:=113^3) (by decide) (by decide) co7639817 rr67609 rr113
private theorem co9262433 : (67609^3).Coprime (137^3) := by decide +kernel
def rs9262433 : List ℕ := combine (67609^3) (137^3) co9262433 rs67609 rs137
theorem rr9262433 : Covers (9262433^3) rs9262433 := PowerfulCRT.product (m:=67609^3) (n:=137^3) (by decide) (by decide) co9262433 rr67609 rr137
private theorem co13048537 : (67609^3).Coprime (193^3) := by decide +kernel
def rs13048537 : List ℕ := combine (67609^3) (193^3) co13048537 rs67609 rs193
theorem rr13048537 : Covers (13048537^3) rs13048537 := PowerfulCRT.product (m:=67609^3) (n:=193^3) (by decide) (by decide) co13048537 rr67609 rr193
private theorem co15752897 : (67609^3).Coprime (233^3) := by decide +kernel
def rs15752897 : List ℕ := combine (67609^3) (233^3) co15752897 rs67609 rs233
theorem rr15752897 : Covers (15752897^3) rs15752897 := PowerfulCRT.product (m:=67609^3) (n:=233^3) (by decide) (by decide) co15752897 rr67609 rr233
private theorem co16293769 : (67609^3).Coprime (241^3) := by decide +kernel
def rs16293769 : List ℕ := combine (67609^3) (241^3) co16293769 rs67609 rs241
theorem rr16293769 : Covers (16293769^3) rs16293769 := PowerfulCRT.product (m:=67609^3) (n:=241^3) (by decide) (by decide) co16293769 rr67609 rr241
private theorem co17375513 : (67609^3).Coprime (257^3) := by decide +kernel
def rs17375513 : List ℕ := combine (67609^3) (257^3) co17375513 rs67609 rs257
theorem rr17375513 : Covers (17375513^3) rs17375513 := PowerfulCRT.product (m:=67609^3) (n:=257^3) (by decide) (by decide) co17375513 rr67609 rr257
private theorem co18998129 : (67609^3).Coprime (281^3) := by decide +kernel
def rs18998129 : List ℕ := combine (67609^3) (281^3) co18998129 rs67609 rs281
theorem rr18998129 : Covers (18998129^3) rs18998129 := PowerfulCRT.product (m:=67609^3) (n:=281^3) (by decide) (by decide) co18998129 rr67609 rr281
private theorem co21161617 : (67609^3).Coprime (313^3) := by decide +kernel
def rs21161617 : List ℕ := combine (67609^3) (313^3) co21161617 rs67609 rs313
theorem rr21161617 : Covers (21161617^3) rs21161617 := PowerfulCRT.product (m:=67609^3) (n:=313^3) (by decide) (by decide) co21161617 rr67609 rr313
private theorem co22784233 : (67609^3).Coprime (337^3) := by decide +kernel
def rs22784233 : List ℕ := combine (67609^3) (337^3) co22784233 rs67609 rs337
theorem rr22784233 : Covers (22784233^3) rs22784233 := PowerfulCRT.product (m:=67609^3) (n:=337^3) (by decide) (by decide) co22784233 rr67609 rr337
private theorem co23865977 : (67609^3).Coprime (353^3) := by decide +kernel
def rs23865977 : List ℕ := combine (67609^3) (353^3) co23865977 rs67609 rs353
theorem rr23865977 : Covers (23865977^3) rs23865977 := PowerfulCRT.product (m:=67609^3) (n:=353^3) (by decide) (by decide) co23865977 rr67609 rr353
private theorem co27111209 : (67609^3).Coprime (401^3) := by decide +kernel
def rs27111209 : List ℕ := combine (67609^3) (401^3) co27111209 rs67609 rs401
theorem rr27111209 : Covers (27111209^3) rs27111209 := PowerfulCRT.product (m:=67609^3) (n:=401^3) (by decide) (by decide) co27111209 rr67609 rr401
private theorem co27652081 : (67609^3).Coprime (409^3) := by decide +kernel
def rs27652081 : List ℕ := combine (67609^3) (409^3) co27652081 rs67609 rs409
theorem rr27652081 : Covers (27652081^3) rs27652081 := PowerfulCRT.product (m:=67609^3) (n:=409^3) (by decide) (by decide) co27652081 rr67609 rr409
private theorem co29274697 : (67609^3).Coprime (433^3) := by decide +kernel
def rs29274697 : List ℕ := combine (67609^3) (433^3) co29274697 rs67609 rs433
theorem rr29274697 : Covers (29274697^3) rs29274697 := PowerfulCRT.product (m:=67609^3) (n:=433^3) (by decide) (by decide) co29274697 rr67609 rr433
private theorem co30356441 : (67609^3).Coprime (449^3) := by decide +kernel
def rs30356441 : List ℕ := combine (67609^3) (449^3) co30356441 rs67609 rs449
theorem rr30356441 : Covers (30356441^3) rs30356441 := PowerfulCRT.product (m:=67609^3) (n:=449^3) (by decide) (by decide) co30356441 rr67609 rr449
private theorem co30897313 : (67609^3).Coprime (457^3) := by decide +kernel
def rs30897313 : List ℕ := combine (67609^3) (457^3) co30897313 rs67609 rs457
theorem rr30897313 : Covers (30897313^3) rs30897313 := PowerfulCRT.product (m:=67609^3) (n:=457^3) (by decide) (by decide) co30897313 rr67609 rr457
private theorem co35224289 : (67609^3).Coprime (521^3) := by decide +kernel
def rs35224289 : List ℕ := combine (67609^3) (521^3) co35224289 rs67609 rs521
theorem rr35224289 : Covers (35224289^3) rs35224289 := PowerfulCRT.product (m:=67609^3) (n:=521^3) (by decide) (by decide) co35224289 rr67609 rr521
private theorem co38469521 : (67609^3).Coprime (569^3) := by decide +kernel
def rs38469521 : List ℕ := combine (67609^3) (569^3) co38469521 rs67609 rs569
theorem rr38469521 : Covers (38469521^3) rs38469521 := PowerfulCRT.product (m:=67609^3) (n:=569^3) (by decide) (by decide) co38469521 rr67609 rr569
private theorem co39010393 : (67609^3).Coprime (577^3) := by decide +kernel
def rs39010393 : List ℕ := combine (67609^3) (577^3) co39010393 rs67609 rs577
theorem rr39010393 : Covers (39010393^3) rs39010393 := PowerfulCRT.product (m:=67609^3) (n:=577^3) (by decide) (by decide) co39010393 rr67609 rr577
private theorem co40092137 : (67609^3).Coprime (593^3) := by decide +kernel
def rs40092137 : List ℕ := combine (67609^3) (593^3) co40092137 rs67609 rs593
theorem rr40092137 : Covers (40092137^3) rs40092137 := PowerfulCRT.product (m:=67609^3) (n:=593^3) (by decide) (by decide) co40092137 rr67609 rr593
private theorem co40633009 : (67609^3).Coprime (601^3) := by decide +kernel
def rs40633009 : List ℕ := combine (67609^3) (601^3) co40633009 rs67609 rs601
theorem rr40633009 : Covers (40633009^3) rs40633009 := PowerfulCRT.product (m:=67609^3) (n:=601^3) (by decide) (by decide) co40633009 rr67609 rr601
private theorem co41714753 : (67609^3).Coprime (617^3) := by decide +kernel
def rs41714753 : List ℕ := combine (67609^3) (617^3) co41714753 rs67609 rs617
theorem rr41714753 : Covers (41714753^3) rs41714753 := PowerfulCRT.product (m:=67609^3) (n:=617^3) (by decide) (by decide) co41714753 rr67609 rr617
private theorem co43337369 : (67609^3).Coprime (641^3) := by decide +kernel
def rs43337369 : List ℕ := combine (67609^3) (641^3) co43337369 rs67609 rs641
theorem rr43337369 : Covers (43337369^3) rs43337369 := PowerfulCRT.product (m:=67609^3) (n:=641^3) (by decide) (by decide) co43337369 rr67609 rr641
private theorem co78761 : (697^3).Coprime (113^3) := by decide +kernel
def rs78761 : List ℕ := combine (697^3) (113^3) co78761 rs697 rs113
theorem rr78761 : Covers (78761^3) rs78761 := PowerfulCRT.product (m:=697^3) (n:=113^3) (by decide) (by decide) co78761 rr697 rr113
private theorem co10790257 : (78761^3).Coprime (137^3) := by decide +kernel
def rs10790257 : List ℕ := combine (78761^3) (137^3) co10790257 rs78761 rs137
theorem rr10790257 : Covers (10790257^3) rs10790257 := PowerfulCRT.product (m:=78761^3) (n:=137^3) (by decide) (by decide) co10790257 rr78761 rr137
private theorem co15200873 : (78761^3).Coprime (193^3) := by decide +kernel
def rs15200873 : List ℕ := combine (78761^3) (193^3) co15200873 rs78761 rs193
theorem rr15200873 : Covers (15200873^3) rs15200873 := PowerfulCRT.product (m:=78761^3) (n:=193^3) (by decide) (by decide) co15200873 rr78761 rr193
private theorem co18351313 : (78761^3).Coprime (233^3) := by decide +kernel
def rs18351313 : List ℕ := combine (78761^3) (233^3) co18351313 rs78761 rs233
theorem rr18351313 : Covers (18351313^3) rs18351313 := PowerfulCRT.product (m:=78761^3) (n:=233^3) (by decide) (by decide) co18351313 rr78761 rr233
private theorem co18981401 : (78761^3).Coprime (241^3) := by decide +kernel
def rs18981401 : List ℕ := combine (78761^3) (241^3) co18981401 rs78761 rs241
theorem rr18981401 : Covers (18981401^3) rs18981401 := PowerfulCRT.product (m:=78761^3) (n:=241^3) (by decide) (by decide) co18981401 rr78761 rr241
private theorem co20241577 : (78761^3).Coprime (257^3) := by decide +kernel
def rs20241577 : List ℕ := combine (78761^3) (257^3) co20241577 rs78761 rs257
theorem rr20241577 : Covers (20241577^3) rs20241577 := PowerfulCRT.product (m:=78761^3) (n:=257^3) (by decide) (by decide) co20241577 rr78761 rr257
private theorem co22131841 : (78761^3).Coprime (281^3) := by decide +kernel
def rs22131841 : List ℕ := combine (78761^3) (281^3) co22131841 rs78761 rs281
theorem rr22131841 : Covers (22131841^3) rs22131841 := PowerfulCRT.product (m:=78761^3) (n:=281^3) (by decide) (by decide) co22131841 rr78761 rr281
private theorem co24652193 : (78761^3).Coprime (313^3) := by decide +kernel
def rs24652193 : List ℕ := combine (78761^3) (313^3) co24652193 rs78761 rs313
theorem rr24652193 : Covers (24652193^3) rs24652193 := PowerfulCRT.product (m:=78761^3) (n:=313^3) (by decide) (by decide) co24652193 rr78761 rr313
private theorem co26542457 : (78761^3).Coprime (337^3) := by decide +kernel
def rs26542457 : List ℕ := combine (78761^3) (337^3) co26542457 rs78761 rs337
theorem rr26542457 : Covers (26542457^3) rs26542457 := PowerfulCRT.product (m:=78761^3) (n:=337^3) (by decide) (by decide) co26542457 rr78761 rr337
private theorem co27802633 : (78761^3).Coprime (353^3) := by decide +kernel
def rs27802633 : List ℕ := combine (78761^3) (353^3) co27802633 rs78761 rs353
theorem rr27802633 : Covers (27802633^3) rs27802633 := PowerfulCRT.product (m:=78761^3) (n:=353^3) (by decide) (by decide) co27802633 rr78761 rr353
private theorem co31583161 : (78761^3).Coprime (401^3) := by decide +kernel
def rs31583161 : List ℕ := combine (78761^3) (401^3) co31583161 rs78761 rs401
theorem rr31583161 : Covers (31583161^3) rs31583161 := PowerfulCRT.product (m:=78761^3) (n:=401^3) (by decide) (by decide) co31583161 rr78761 rr401
private theorem co32213249 : (78761^3).Coprime (409^3) := by decide +kernel
def rs32213249 : List ℕ := combine (78761^3) (409^3) co32213249 rs78761 rs409
theorem rr32213249 : Covers (32213249^3) rs32213249 := PowerfulCRT.product (m:=78761^3) (n:=409^3) (by decide) (by decide) co32213249 rr78761 rr409
private theorem co34103513 : (78761^3).Coprime (433^3) := by decide +kernel
def rs34103513 : List ℕ := combine (78761^3) (433^3) co34103513 rs78761 rs433
theorem rr34103513 : Covers (34103513^3) rs34103513 := PowerfulCRT.product (m:=78761^3) (n:=433^3) (by decide) (by decide) co34103513 rr78761 rr433
private theorem co35363689 : (78761^3).Coprime (449^3) := by decide +kernel
def rs35363689 : List ℕ := combine (78761^3) (449^3) co35363689 rs78761 rs449
theorem rr35363689 : Covers (35363689^3) rs35363689 := PowerfulCRT.product (m:=78761^3) (n:=449^3) (by decide) (by decide) co35363689 rr78761 rr449
private theorem co35993777 : (78761^3).Coprime (457^3) := by decide +kernel
def rs35993777 : List ℕ := combine (78761^3) (457^3) co35993777 rs78761 rs457
theorem rr35993777 : Covers (35993777^3) rs35993777 := PowerfulCRT.product (m:=78761^3) (n:=457^3) (by decide) (by decide) co35993777 rr78761 rr457
private theorem co41034481 : (78761^3).Coprime (521^3) := by decide +kernel
def rs41034481 : List ℕ := combine (78761^3) (521^3) co41034481 rs78761 rs521
theorem rr41034481 : Covers (41034481^3) rs41034481 := PowerfulCRT.product (m:=78761^3) (n:=521^3) (by decide) (by decide) co41034481 rr78761 rr521
private theorem co44815009 : (78761^3).Coprime (569^3) := by decide +kernel
def rs44815009 : List ℕ := combine (78761^3) (569^3) co44815009 rs78761 rs569
theorem rr44815009 : Covers (44815009^3) rs44815009 := PowerfulCRT.product (m:=78761^3) (n:=569^3) (by decide) (by decide) co44815009 rr78761 rr569
private theorem co45445097 : (78761^3).Coprime (577^3) := by decide +kernel
def rs45445097 : List ℕ := combine (78761^3) (577^3) co45445097 rs78761 rs577
theorem rr45445097 : Covers (45445097^3) rs45445097 := PowerfulCRT.product (m:=78761^3) (n:=577^3) (by decide) (by decide) co45445097 rr78761 rr577
private theorem co46705273 : (78761^3).Coprime (593^3) := by decide +kernel
def rs46705273 : List ℕ := combine (78761^3) (593^3) co46705273 rs78761 rs593
theorem rr46705273 : Covers (46705273^3) rs46705273 := PowerfulCRT.product (m:=78761^3) (n:=593^3) (by decide) (by decide) co46705273 rr78761 rr593
private theorem co47335361 : (78761^3).Coprime (601^3) := by decide +kernel
def rs47335361 : List ℕ := combine (78761^3) (601^3) co47335361 rs78761 rs601
theorem rr47335361 : Covers (47335361^3) rs47335361 := PowerfulCRT.product (m:=78761^3) (n:=601^3) (by decide) (by decide) co47335361 rr78761 rr601
private theorem co95489 : (697^3).Coprime (137^3) := by decide +kernel
def rs95489 : List ℕ := combine (697^3) (137^3) co95489 rs697 rs137
theorem rr95489 : Covers (95489^3) rs95489 := PowerfulCRT.product (m:=697^3) (n:=137^3) (by decide) (by decide) co95489 rr697 rr137
private theorem co18429377 : (95489^3).Coprime (193^3) := by decide +kernel
def rs18429377 : List ℕ := combine (95489^3) (193^3) co18429377 rs95489 rs193
theorem rr18429377 : Covers (18429377^3) rs18429377 := PowerfulCRT.product (m:=95489^3) (n:=193^3) (by decide) (by decide) co18429377 rr95489 rr193
private theorem co22248937 : (95489^3).Coprime (233^3) := by decide +kernel
def rs22248937 : List ℕ := combine (95489^3) (233^3) co22248937 rs95489 rs233
theorem rr22248937 : Covers (22248937^3) rs22248937 := PowerfulCRT.product (m:=95489^3) (n:=233^3) (by decide) (by decide) co22248937 rr95489 rr233
private theorem co23012849 : (95489^3).Coprime (241^3) := by decide +kernel
def rs23012849 : List ℕ := combine (95489^3) (241^3) co23012849 rs95489 rs241
theorem rr23012849 : Covers (23012849^3) rs23012849 := PowerfulCRT.product (m:=95489^3) (n:=241^3) (by decide) (by decide) co23012849 rr95489 rr241
private theorem co24540673 : (95489^3).Coprime (257^3) := by decide +kernel
def rs24540673 : List ℕ := combine (95489^3) (257^3) co24540673 rs95489 rs257
theorem rr24540673 : Covers (24540673^3) rs24540673 := PowerfulCRT.product (m:=95489^3) (n:=257^3) (by decide) (by decide) co24540673 rr95489 rr257
private theorem co26832409 : (95489^3).Coprime (281^3) := by decide +kernel
def rs26832409 : List ℕ := combine (95489^3) (281^3) co26832409 rs95489 rs281
theorem rr26832409 : Covers (26832409^3) rs26832409 := PowerfulCRT.product (m:=95489^3) (n:=281^3) (by decide) (by decide) co26832409 rr95489 rr281
private theorem co29888057 : (95489^3).Coprime (313^3) := by decide +kernel
def rs29888057 : List ℕ := combine (95489^3) (313^3) co29888057 rs95489 rs313
theorem rr29888057 : Covers (29888057^3) rs29888057 := PowerfulCRT.product (m:=95489^3) (n:=313^3) (by decide) (by decide) co29888057 rr95489 rr313
private theorem co32179793 : (95489^3).Coprime (337^3) := by decide +kernel
def rs32179793 : List ℕ := combine (95489^3) (337^3) co32179793 rs95489 rs337
theorem rr32179793 : Covers (32179793^3) rs32179793 := PowerfulCRT.product (m:=95489^3) (n:=337^3) (by decide) (by decide) co32179793 rr95489 rr337
private theorem co33707617 : (95489^3).Coprime (353^3) := by decide +kernel
def rs33707617 : List ℕ := combine (95489^3) (353^3) co33707617 rs95489 rs353
theorem rr33707617 : Covers (33707617^3) rs33707617 := PowerfulCRT.product (m:=95489^3) (n:=353^3) (by decide) (by decide) co33707617 rr95489 rr353
private theorem co38291089 : (95489^3).Coprime (401^3) := by decide +kernel
def rs38291089 : List ℕ := combine (95489^3) (401^3) co38291089 rs95489 rs401
theorem rr38291089 : Covers (38291089^3) rs38291089 := PowerfulCRT.product (m:=95489^3) (n:=401^3) (by decide) (by decide) co38291089 rr95489 rr401
private theorem co39055001 : (95489^3).Coprime (409^3) := by decide +kernel
def rs39055001 : List ℕ := combine (95489^3) (409^3) co39055001 rs95489 rs409
theorem rr39055001 : Covers (39055001^3) rs39055001 := PowerfulCRT.product (m:=95489^3) (n:=409^3) (by decide) (by decide) co39055001 rr95489 rr409
private theorem co41346737 : (95489^3).Coprime (433^3) := by decide +kernel
def rs41346737 : List ℕ := combine (95489^3) (433^3) co41346737 rs95489 rs433
theorem rr41346737 : Covers (41346737^3) rs41346737 := PowerfulCRT.product (m:=95489^3) (n:=433^3) (by decide) (by decide) co41346737 rr95489 rr433
private theorem co42874561 : (95489^3).Coprime (449^3) := by decide +kernel
def rs42874561 : List ℕ := combine (95489^3) (449^3) co42874561 rs95489 rs449
theorem rr42874561 : Covers (42874561^3) rs42874561 := PowerfulCRT.product (m:=95489^3) (n:=449^3) (by decide) (by decide) co42874561 rr95489 rr449
private theorem co43638473 : (95489^3).Coprime (457^3) := by decide +kernel
def rs43638473 : List ℕ := combine (95489^3) (457^3) co43638473 rs95489 rs457
theorem rr43638473 : Covers (43638473^3) rs43638473 := PowerfulCRT.product (m:=95489^3) (n:=457^3) (by decide) (by decide) co43638473 rr95489 rr457
private theorem co49749769 : (95489^3).Coprime (521^3) := by decide +kernel
def rs49749769 : List ℕ := combine (95489^3) (521^3) co49749769 rs95489 rs521
theorem rr49749769 : Covers (49749769^3) rs49749769 := PowerfulCRT.product (m:=95489^3) (n:=521^3) (by decide) (by decide) co49749769 rr95489 rr521
private theorem co134521 : (697^3).Coprime (193^3) := by decide +kernel
def rs134521 : List ℕ := combine (697^3) (193^3) co134521 rs697 rs193
theorem rr134521 : Covers (134521^3) rs134521 := PowerfulCRT.product (m:=697^3) (n:=193^3) (by decide) (by decide) co134521 rr697 rr193
private theorem co31343393 : (134521^3).Coprime (233^3) := by decide +kernel
def rs31343393 : List ℕ := combine (134521^3) (233^3) co31343393 rs134521 rs233
theorem rr31343393 : Covers (31343393^3) rs31343393 := PowerfulCRT.product (m:=134521^3) (n:=233^3) (by decide) (by decide) co31343393 rr134521 rr233
private theorem co32419561 : (134521^3).Coprime (241^3) := by decide +kernel
def rs32419561 : List ℕ := combine (134521^3) (241^3) co32419561 rs134521 rs241
theorem rr32419561 : Covers (32419561^3) rs32419561 := PowerfulCRT.product (m:=134521^3) (n:=241^3) (by decide) (by decide) co32419561 rr134521 rr241
private theorem co34571897 : (134521^3).Coprime (257^3) := by decide +kernel
def rs34571897 : List ℕ := combine (134521^3) (257^3) co34571897 rs134521 rs257
theorem rr34571897 : Covers (34571897^3) rs34571897 := PowerfulCRT.product (m:=134521^3) (n:=257^3) (by decide) (by decide) co34571897 rr134521 rr257
private theorem co37800401 : (134521^3).Coprime (281^3) := by decide +kernel
def rs37800401 : List ℕ := combine (134521^3) (281^3) co37800401 rs134521 rs281
theorem rr37800401 : Covers (37800401^3) rs37800401 := PowerfulCRT.product (m:=134521^3) (n:=281^3) (by decide) (by decide) co37800401 rr134521 rr281
private theorem co42105073 : (134521^3).Coprime (313^3) := by decide +kernel
def rs42105073 : List ℕ := combine (134521^3) (313^3) co42105073 rs134521 rs313
theorem rr42105073 : Covers (42105073^3) rs42105073 := PowerfulCRT.product (m:=134521^3) (n:=313^3) (by decide) (by decide) co42105073 rr134521 rr313
private theorem co45333577 : (134521^3).Coprime (337^3) := by decide +kernel
def rs45333577 : List ℕ := combine (134521^3) (337^3) co45333577 rs134521 rs337
theorem rr45333577 : Covers (45333577^3) rs45333577 := PowerfulCRT.product (m:=134521^3) (n:=337^3) (by decide) (by decide) co45333577 rr134521 rr337
private theorem co47485913 : (134521^3).Coprime (353^3) := by decide +kernel
def rs47485913 : List ℕ := combine (134521^3) (353^3) co47485913 rs134521 rs353
theorem rr47485913 : Covers (47485913^3) rs47485913 := PowerfulCRT.product (m:=134521^3) (n:=353^3) (by decide) (by decide) co47485913 rr134521 rr353
private theorem co53942921 : (134521^3).Coprime (401^3) := by decide +kernel
def rs53942921 : List ℕ := combine (134521^3) (401^3) co53942921 rs134521 rs401
theorem rr53942921 : Covers (53942921^3) rs53942921 := PowerfulCRT.product (m:=134521^3) (n:=401^3) (by decide) (by decide) co53942921 rr134521 rr401
private theorem co55019089 : (134521^3).Coprime (409^3) := by decide +kernel
def rs55019089 : List ℕ := combine (134521^3) (409^3) co55019089 rs134521 rs409
theorem rr55019089 : Covers (55019089^3) rs55019089 := PowerfulCRT.product (m:=134521^3) (n:=409^3) (by decide) (by decide) co55019089 rr134521 rr409
private theorem co58247593 : (134521^3).Coprime (433^3) := by decide +kernel
def rs58247593 : List ℕ := combine (134521^3) (433^3) co58247593 rs134521 rs433
theorem rr58247593 : Covers (58247593^3) rs58247593 := PowerfulCRT.product (m:=134521^3) (n:=433^3) (by decide) (by decide) co58247593 rr134521 rr433
private theorem co60399929 : (134521^3).Coprime (449^3) := by decide +kernel
def rs60399929 : List ℕ := combine (134521^3) (449^3) co60399929 rs134521 rs449
theorem rr60399929 : Covers (60399929^3) rs60399929 := PowerfulCRT.product (m:=134521^3) (n:=449^3) (by decide) (by decide) co60399929 rr134521 rr449
private theorem co61476097 : (134521^3).Coprime (457^3) := by decide +kernel
def rs61476097 : List ℕ := combine (134521^3) (457^3) co61476097 rs134521 rs457
theorem rr61476097 : Covers (61476097^3) rs61476097 := PowerfulCRT.product (m:=134521^3) (n:=457^3) (by decide) (by decide) co61476097 rr134521 rr457
private theorem co162401 : (697^3).Coprime (233^3) := by decide +kernel
def rs162401 : List ℕ := combine (697^3) (233^3) co162401 rs697 rs233
theorem rr162401 : Covers (162401^3) rs162401 := PowerfulCRT.product (m:=697^3) (n:=233^3) (by decide) (by decide) co162401 rr697 rr233
private theorem co39138641 : (162401^3).Coprime (241^3) := by decide +kernel
def rs39138641 : List ℕ := combine (162401^3) (241^3) co39138641 rs162401 rs241
theorem rr39138641 : Covers (39138641^3) rs39138641 := PowerfulCRT.product (m:=162401^3) (n:=241^3) (by decide) (by decide) co39138641 rr162401 rr241
private theorem co41737057 : (162401^3).Coprime (257^3) := by decide +kernel
def rs41737057 : List ℕ := combine (162401^3) (257^3) co41737057 rs162401 rs257
theorem rr41737057 : Covers (41737057^3) rs41737057 := PowerfulCRT.product (m:=162401^3) (n:=257^3) (by decide) (by decide) co41737057 rr162401 rr257
private theorem co45634681 : (162401^3).Coprime (281^3) := by decide +kernel
def rs45634681 : List ℕ := combine (162401^3) (281^3) co45634681 rs162401 rs281
theorem rr45634681 : Covers (45634681^3) rs45634681 := PowerfulCRT.product (m:=162401^3) (n:=281^3) (by decide) (by decide) co45634681 rr162401 rr281
private theorem co50831513 : (162401^3).Coprime (313^3) := by decide +kernel
def rs50831513 : List ℕ := combine (162401^3) (313^3) co50831513 rs162401 rs313
theorem rr50831513 : Covers (50831513^3) rs50831513 := PowerfulCRT.product (m:=162401^3) (n:=313^3) (by decide) (by decide) co50831513 rr162401 rr313
private theorem co54729137 : (162401^3).Coprime (337^3) := by decide +kernel
def rs54729137 : List ℕ := combine (162401^3) (337^3) co54729137 rs162401 rs337
theorem rr54729137 : Covers (54729137^3) rs54729137 := PowerfulCRT.product (m:=162401^3) (n:=337^3) (by decide) (by decide) co54729137 rr162401 rr337
private theorem co57327553 : (162401^3).Coprime (353^3) := by decide +kernel
def rs57327553 : List ℕ := combine (162401^3) (353^3) co57327553 rs162401 rs353
theorem rr57327553 : Covers (57327553^3) rs57327553 := PowerfulCRT.product (m:=162401^3) (n:=353^3) (by decide) (by decide) co57327553 rr162401 rr353
private theorem co65122801 : (162401^3).Coprime (401^3) := by decide +kernel
def rs65122801 : List ℕ := combine (162401^3) (401^3) co65122801 rs162401 rs401
theorem rr65122801 : Covers (65122801^3) rs65122801 := PowerfulCRT.product (m:=162401^3) (n:=401^3) (by decide) (by decide) co65122801 rr162401 rr401
private theorem co66422009 : (162401^3).Coprime (409^3) := by decide +kernel
def rs66422009 : List ℕ := combine (162401^3) (409^3) co66422009 rs162401 rs409
theorem rr66422009 : Covers (66422009^3) rs66422009 := PowerfulCRT.product (m:=162401^3) (n:=409^3) (by decide) (by decide) co66422009 rr162401 rr409
private theorem co167977 : (697^3).Coprime (241^3) := by decide +kernel
def rs167977 : List ℕ := combine (697^3) (241^3) co167977 rs697 rs241
theorem rr167977 : Covers (167977^3) rs167977 := PowerfulCRT.product (m:=697^3) (n:=241^3) (by decide) (by decide) co167977 rr697 rr241
private theorem co43170089 : (167977^3).Coprime (257^3) := by decide +kernel
def rs43170089 : List ℕ := combine (167977^3) (257^3) co43170089 rs167977 rs257
theorem rr43170089 : Covers (43170089^3) rs43170089 := PowerfulCRT.product (m:=167977^3) (n:=257^3) (by decide) (by decide) co43170089 rr167977 rr257
private theorem co47201537 : (167977^3).Coprime (281^3) := by decide +kernel
def rs47201537 : List ℕ := combine (167977^3) (281^3) co47201537 rs167977 rs281
theorem rr47201537 : Covers (47201537^3) rs47201537 := PowerfulCRT.product (m:=167977^3) (n:=281^3) (by decide) (by decide) co47201537 rr167977 rr281
private theorem co52576801 : (167977^3).Coprime (313^3) := by decide +kernel
def rs52576801 : List ℕ := combine (167977^3) (313^3) co52576801 rs167977 rs313
theorem rr52576801 : Covers (52576801^3) rs52576801 := PowerfulCRT.product (m:=167977^3) (n:=313^3) (by decide) (by decide) co52576801 rr167977 rr313
private theorem co56608249 : (167977^3).Coprime (337^3) := by decide +kernel
def rs56608249 : List ℕ := combine (167977^3) (337^3) co56608249 rs167977 rs337
theorem rr56608249 : Covers (56608249^3) rs56608249 := PowerfulCRT.product (m:=167977^3) (n:=337^3) (by decide) (by decide) co56608249 rr167977 rr337
private theorem co59295881 : (167977^3).Coprime (353^3) := by decide +kernel
def rs59295881 : List ℕ := combine (167977^3) (353^3) co59295881 rs167977 rs353
theorem rr59295881 : Covers (59295881^3) rs59295881 := PowerfulCRT.product (m:=167977^3) (n:=353^3) (by decide) (by decide) co59295881 rr167977 rr353
private theorem co67358777 : (167977^3).Coprime (401^3) := by decide +kernel
def rs67358777 : List ℕ := combine (167977^3) (401^3) co67358777 rs167977 rs401
theorem rr67358777 : Covers (67358777^3) rs67358777 := PowerfulCRT.product (m:=167977^3) (n:=401^3) (by decide) (by decide) co67358777 rr167977 rr401
private theorem co68702593 : (167977^3).Coprime (409^3) := by decide +kernel
def rs68702593 : List ℕ := combine (167977^3) (409^3) co68702593 rs167977 rs409
theorem rr68702593 : Covers (68702593^3) rs68702593 := PowerfulCRT.product (m:=167977^3) (n:=409^3) (by decide) (by decide) co68702593 rr167977 rr409
private theorem co179129 : (697^3).Coprime (257^3) := by decide +kernel
def rs179129 : List ℕ := combine (697^3) (257^3) co179129 rs697 rs257
theorem rr179129 : Covers (179129^3) rs179129 := PowerfulCRT.product (m:=697^3) (n:=257^3) (by decide) (by decide) co179129 rr697 rr257
private theorem co50335249 : (179129^3).Coprime (281^3) := by decide +kernel
def rs50335249 : List ℕ := combine (179129^3) (281^3) co50335249 rs179129 rs281
theorem rr50335249 : Covers (50335249^3) rs50335249 := PowerfulCRT.product (m:=179129^3) (n:=281^3) (by decide) (by decide) co50335249 rr179129 rr281
private theorem co56067377 : (179129^3).Coprime (313^3) := by decide +kernel
def rs56067377 : List ℕ := combine (179129^3) (313^3) co56067377 rs179129 rs313
theorem rr56067377 : Covers (56067377^3) rs56067377 := PowerfulCRT.product (m:=179129^3) (n:=313^3) (by decide) (by decide) co56067377 rr179129 rr313
private theorem co60366473 : (179129^3).Coprime (337^3) := by decide +kernel
def rs60366473 : List ℕ := combine (179129^3) (337^3) co60366473 rs179129 rs337
theorem rr60366473 : Covers (60366473^3) rs60366473 := PowerfulCRT.product (m:=179129^3) (n:=337^3) (by decide) (by decide) co60366473 rr179129 rr337
private theorem co63232537 : (179129^3).Coprime (353^3) := by decide +kernel
def rs63232537 : List ℕ := combine (179129^3) (353^3) co63232537 rs179129 rs353
theorem rr63232537 : Covers (63232537^3) rs63232537 := PowerfulCRT.product (m:=179129^3) (n:=353^3) (by decide) (by decide) co63232537 rr179129 rr353
private theorem co71830729 : (179129^3).Coprime (401^3) := by decide +kernel
def rs71830729 : List ℕ := combine (179129^3) (401^3) co71830729 rs179129 rs401
theorem rr71830729 : Covers (71830729^3) rs71830729 := PowerfulCRT.product (m:=179129^3) (n:=401^3) (by decide) (by decide) co71830729 rr179129 rr401
private theorem co195857 : (697^3).Coprime (281^3) := by decide +kernel
def rs195857 : List ℕ := combine (697^3) (281^3) co195857 rs697 rs281
theorem rr195857 : Covers (195857^3) rs195857 := PowerfulCRT.product (m:=697^3) (n:=281^3) (by decide) (by decide) co195857 rr697 rr281
private theorem co61303241 : (195857^3).Coprime (313^3) := by decide +kernel
def rs61303241 : List ℕ := combine (195857^3) (313^3) co61303241 rs195857 rs313
theorem rr61303241 : Covers (61303241^3) rs61303241 := PowerfulCRT.product (m:=195857^3) (n:=313^3) (by decide) (by decide) co61303241 rr195857 rr313
private theorem co66003809 : (195857^3).Coprime (337^3) := by decide +kernel
def rs66003809 : List ℕ := combine (195857^3) (337^3) co66003809 rs195857 rs337
theorem rr66003809 : Covers (66003809^3) rs66003809 := PowerfulCRT.product (m:=195857^3) (n:=337^3) (by decide) (by decide) co66003809 rr195857 rr337
private theorem co69137521 : (195857^3).Coprime (353^3) := by decide +kernel
def rs69137521 : List ℕ := combine (195857^3) (353^3) co69137521 rs195857 rs353
theorem rr69137521 : Covers (69137521^3) rs69137521 := PowerfulCRT.product (m:=195857^3) (n:=353^3) (by decide) (by decide) co69137521 rr195857 rr353
private theorem co218161 : (697^3).Coprime (313^3) := by decide +kernel
def rs218161 : List ℕ := combine (697^3) (313^3) co218161 rs697 rs313
theorem rr218161 : Covers (218161^3) rs218161 := PowerfulCRT.product (m:=697^3) (n:=313^3) (by decide) (by decide) co218161 rr697 rr313
private theorem co73520257 : (218161^3).Coprime (337^3) := by decide +kernel
def rs73520257 : List ℕ := combine (218161^3) (337^3) co73520257 rs218161 rs337
theorem rr73520257 : Covers (73520257^3) rs73520257 := PowerfulCRT.product (m:=218161^3) (n:=337^3) (by decide) (by decide) co73520257 rr218161 rr337
private theorem co77010833 : (218161^3).Coprime (353^3) := by decide +kernel
def rs77010833 : List ℕ := combine (218161^3) (353^3) co77010833 rs218161 rs353
theorem rr77010833 : Covers (77010833^3) rs77010833 := PowerfulCRT.product (m:=218161^3) (n:=353^3) (by decide) (by decide) co77010833 rr218161 rr353
private theorem co1241 : (17^3).Coprime (73^3) := by decide +kernel
def rs1241 : List ℕ := combine (17^3) (73^3) co1241 rs17 rs73
theorem rr1241 : Covers (1241^3) rs1241 := PowerfulCRT.product (m:=17^3) (n:=73^3) (by decide) (by decide) co1241 rr17 rr73
private theorem co110449 : (1241^3).Coprime (89^3) := by decide +kernel
def rs110449 : List ℕ := combine (1241^3) (89^3) co110449 rs1241 rs89
theorem rr110449 : Covers (110449^3) rs110449 := PowerfulCRT.product (m:=1241^3) (n:=89^3) (by decide) (by decide) co110449 rr1241 rr89
private theorem co10713553 : (110449^3).Coprime (97^3) := by decide +kernel
def rs10713553 : List ℕ := combine (110449^3) (97^3) co10713553 rs110449 rs97
theorem rr10713553 : Covers (10713553^3) rs10713553 := PowerfulCRT.product (m:=110449^3) (n:=97^3) (by decide) (by decide) co10713553 rr110449 rr97
private theorem co12480737 : (110449^3).Coprime (113^3) := by decide +kernel
def rs12480737 : List ℕ := combine (110449^3) (113^3) co12480737 rs110449 rs113
theorem rr12480737 : Covers (12480737^3) rs12480737 := PowerfulCRT.product (m:=110449^3) (n:=113^3) (by decide) (by decide) co12480737 rr110449 rr113
private theorem co15131513 : (110449^3).Coprime (137^3) := by decide +kernel
def rs15131513 : List ℕ := combine (110449^3) (137^3) co15131513 rs110449 rs137
theorem rr15131513 : Covers (15131513^3) rs15131513 := PowerfulCRT.product (m:=110449^3) (n:=137^3) (by decide) (by decide) co15131513 rr110449 rr137
private theorem co21316657 : (110449^3).Coprime (193^3) := by decide +kernel
def rs21316657 : List ℕ := combine (110449^3) (193^3) co21316657 rs110449 rs193
theorem rr21316657 : Covers (21316657^3) rs21316657 := PowerfulCRT.product (m:=110449^3) (n:=193^3) (by decide) (by decide) co21316657 rr110449 rr193
private theorem co25734617 : (110449^3).Coprime (233^3) := by decide +kernel
def rs25734617 : List ℕ := combine (110449^3) (233^3) co25734617 rs110449 rs233
theorem rr25734617 : Covers (25734617^3) rs25734617 := PowerfulCRT.product (m:=110449^3) (n:=233^3) (by decide) (by decide) co25734617 rr110449 rr233
private theorem co26618209 : (110449^3).Coprime (241^3) := by decide +kernel
def rs26618209 : List ℕ := combine (110449^3) (241^3) co26618209 rs110449 rs241
theorem rr26618209 : Covers (26618209^3) rs26618209 := PowerfulCRT.product (m:=110449^3) (n:=241^3) (by decide) (by decide) co26618209 rr110449 rr241
private theorem co28385393 : (110449^3).Coprime (257^3) := by decide +kernel
def rs28385393 : List ℕ := combine (110449^3) (257^3) co28385393 rs110449 rs257
theorem rr28385393 : Covers (28385393^3) rs28385393 := PowerfulCRT.product (m:=110449^3) (n:=257^3) (by decide) (by decide) co28385393 rr110449 rr257
private theorem co31036169 : (110449^3).Coprime (281^3) := by decide +kernel
def rs31036169 : List ℕ := combine (110449^3) (281^3) co31036169 rs110449 rs281
theorem rr31036169 : Covers (31036169^3) rs31036169 := PowerfulCRT.product (m:=110449^3) (n:=281^3) (by decide) (by decide) co31036169 rr110449 rr281
private theorem co34570537 : (110449^3).Coprime (313^3) := by decide +kernel
def rs34570537 : List ℕ := combine (110449^3) (313^3) co34570537 rs110449 rs313
theorem rr34570537 : Covers (34570537^3) rs34570537 := PowerfulCRT.product (m:=110449^3) (n:=313^3) (by decide) (by decide) co34570537 rr110449 rr313
private theorem co37221313 : (110449^3).Coprime (337^3) := by decide +kernel
def rs37221313 : List ℕ := combine (110449^3) (337^3) co37221313 rs110449 rs337
theorem rr37221313 : Covers (37221313^3) rs37221313 := PowerfulCRT.product (m:=110449^3) (n:=337^3) (by decide) (by decide) co37221313 rr110449 rr337
private theorem co38988497 : (110449^3).Coprime (353^3) := by decide +kernel
def rs38988497 : List ℕ := combine (110449^3) (353^3) co38988497 rs110449 rs353
theorem rr38988497 : Covers (38988497^3) rs38988497 := PowerfulCRT.product (m:=110449^3) (n:=353^3) (by decide) (by decide) co38988497 rr110449 rr353
private theorem co44290049 : (110449^3).Coprime (401^3) := by decide +kernel
def rs44290049 : List ℕ := combine (110449^3) (401^3) co44290049 rs110449 rs401
theorem rr44290049 : Covers (44290049^3) rs44290049 := PowerfulCRT.product (m:=110449^3) (n:=401^3) (by decide) (by decide) co44290049 rr110449 rr401
private theorem co45173641 : (110449^3).Coprime (409^3) := by decide +kernel
def rs45173641 : List ℕ := combine (110449^3) (409^3) co45173641 rs110449 rs409
theorem rr45173641 : Covers (45173641^3) rs45173641 := PowerfulCRT.product (m:=110449^3) (n:=409^3) (by decide) (by decide) co45173641 rr110449 rr409
private theorem co47824417 : (110449^3).Coprime (433^3) := by decide +kernel
def rs47824417 : List ℕ := combine (110449^3) (433^3) co47824417 rs110449 rs433
theorem rr47824417 : Covers (47824417^3) rs47824417 := PowerfulCRT.product (m:=110449^3) (n:=433^3) (by decide) (by decide) co47824417 rr110449 rr433
private theorem co49591601 : (110449^3).Coprime (449^3) := by decide +kernel
def rs49591601 : List ℕ := combine (110449^3) (449^3) co49591601 rs110449 rs449
theorem rr49591601 : Covers (49591601^3) rs49591601 := PowerfulCRT.product (m:=110449^3) (n:=449^3) (by decide) (by decide) co49591601 rr110449 rr449
private theorem co50475193 : (110449^3).Coprime (457^3) := by decide +kernel
def rs50475193 : List ℕ := combine (110449^3) (457^3) co50475193 rs110449 rs457
theorem rr50475193 : Covers (50475193^3) rs50475193 := PowerfulCRT.product (m:=110449^3) (n:=457^3) (by decide) (by decide) co50475193 rr110449 rr457
private theorem co120377 : (1241^3).Coprime (97^3) := by decide +kernel
def rs120377 : List ℕ := combine (1241^3) (97^3) co120377 rs1241 rs97
theorem rr120377 : Covers (120377^3) rs120377 := PowerfulCRT.product (m:=1241^3) (n:=97^3) (by decide) (by decide) co120377 rr1241 rr97
private theorem co13602601 : (120377^3).Coprime (113^3) := by decide +kernel
def rs13602601 : List ℕ := combine (120377^3) (113^3) co13602601 rs120377 rs113
theorem rr13602601 : Covers (13602601^3) rs13602601 := PowerfulCRT.product (m:=120377^3) (n:=113^3) (by decide) (by decide) co13602601 rr120377 rr113
private theorem co16491649 : (120377^3).Coprime (137^3) := by decide +kernel
def rs16491649 : List ℕ := combine (120377^3) (137^3) co16491649 rs120377 rs137
theorem rr16491649 : Covers (16491649^3) rs16491649 := PowerfulCRT.product (m:=120377^3) (n:=137^3) (by decide) (by decide) co16491649 rr120377 rr137
private theorem co23232761 : (120377^3).Coprime (193^3) := by decide +kernel
def rs23232761 : List ℕ := combine (120377^3) (193^3) co23232761 rs120377 rs193
theorem rr23232761 : Covers (23232761^3) rs23232761 := PowerfulCRT.product (m:=120377^3) (n:=193^3) (by decide) (by decide) co23232761 rr120377 rr193
private theorem co28047841 : (120377^3).Coprime (233^3) := by decide +kernel
def rs28047841 : List ℕ := combine (120377^3) (233^3) co28047841 rs120377 rs233
theorem rr28047841 : Covers (28047841^3) rs28047841 := PowerfulCRT.product (m:=120377^3) (n:=233^3) (by decide) (by decide) co28047841 rr120377 rr233
private theorem co29010857 : (120377^3).Coprime (241^3) := by decide +kernel
def rs29010857 : List ℕ := combine (120377^3) (241^3) co29010857 rs120377 rs241
theorem rr29010857 : Covers (29010857^3) rs29010857 := PowerfulCRT.product (m:=120377^3) (n:=241^3) (by decide) (by decide) co29010857 rr120377 rr241
private theorem co30936889 : (120377^3).Coprime (257^3) := by decide +kernel
def rs30936889 : List ℕ := combine (120377^3) (257^3) co30936889 rs120377 rs257
theorem rr30936889 : Covers (30936889^3) rs30936889 := PowerfulCRT.product (m:=120377^3) (n:=257^3) (by decide) (by decide) co30936889 rr120377 rr257
private theorem co33825937 : (120377^3).Coprime (281^3) := by decide +kernel
def rs33825937 : List ℕ := combine (120377^3) (281^3) co33825937 rs120377 rs281
theorem rr33825937 : Covers (33825937^3) rs33825937 := PowerfulCRT.product (m:=120377^3) (n:=281^3) (by decide) (by decide) co33825937 rr120377 rr281
private theorem co37678001 : (120377^3).Coprime (313^3) := by decide +kernel
def rs37678001 : List ℕ := combine (120377^3) (313^3) co37678001 rs120377 rs313
theorem rr37678001 : Covers (37678001^3) rs37678001 := PowerfulCRT.product (m:=120377^3) (n:=313^3) (by decide) (by decide) co37678001 rr120377 rr313
private theorem co40567049 : (120377^3).Coprime (337^3) := by decide +kernel
def rs40567049 : List ℕ := combine (120377^3) (337^3) co40567049 rs120377 rs337
theorem rr40567049 : Covers (40567049^3) rs40567049 := PowerfulCRT.product (m:=120377^3) (n:=337^3) (by decide) (by decide) co40567049 rr120377 rr337
private theorem co42493081 : (120377^3).Coprime (353^3) := by decide +kernel
def rs42493081 : List ℕ := combine (120377^3) (353^3) co42493081 rs120377 rs353
theorem rr42493081 : Covers (42493081^3) rs42493081 := PowerfulCRT.product (m:=120377^3) (n:=353^3) (by decide) (by decide) co42493081 rr120377 rr353
private theorem co48271177 : (120377^3).Coprime (401^3) := by decide +kernel
def rs48271177 : List ℕ := combine (120377^3) (401^3) co48271177 rs120377 rs401
theorem rr48271177 : Covers (48271177^3) rs48271177 := PowerfulCRT.product (m:=120377^3) (n:=401^3) (by decide) (by decide) co48271177 rr120377 rr401
private theorem co49234193 : (120377^3).Coprime (409^3) := by decide +kernel
def rs49234193 : List ℕ := combine (120377^3) (409^3) co49234193 rs120377 rs409
theorem rr49234193 : Covers (49234193^3) rs49234193 := PowerfulCRT.product (m:=120377^3) (n:=409^3) (by decide) (by decide) co49234193 rr120377 rr409
private theorem co52123241 : (120377^3).Coprime (433^3) := by decide +kernel
def rs52123241 : List ℕ := combine (120377^3) (433^3) co52123241 rs120377 rs433
theorem rr52123241 : Covers (52123241^3) rs52123241 := PowerfulCRT.product (m:=120377^3) (n:=433^3) (by decide) (by decide) co52123241 rr120377 rr433
private theorem co54049273 : (120377^3).Coprime (449^3) := by decide +kernel
def rs54049273 : List ℕ := combine (120377^3) (449^3) co54049273 rs120377 rs449
theorem rr54049273 : Covers (54049273^3) rs54049273 := PowerfulCRT.product (m:=120377^3) (n:=449^3) (by decide) (by decide) co54049273 rr120377 rr449
private theorem co55012289 : (120377^3).Coprime (457^3) := by decide +kernel
def rs55012289 : List ℕ := combine (120377^3) (457^3) co55012289 rs120377 rs457
theorem rr55012289 : Covers (55012289^3) rs55012289 := PowerfulCRT.product (m:=120377^3) (n:=457^3) (by decide) (by decide) co55012289 rr120377 rr457
private theorem co140233 : (1241^3).Coprime (113^3) := by decide +kernel
def rs140233 : List ℕ := combine (1241^3) (113^3) co140233 rs1241 rs113
theorem rr140233 : Covers (140233^3) rs140233 := PowerfulCRT.product (m:=1241^3) (n:=113^3) (by decide) (by decide) co140233 rr1241 rr113
private theorem co19211921 : (140233^3).Coprime (137^3) := by decide +kernel
def rs19211921 : List ℕ := combine (140233^3) (137^3) co19211921 rs140233 rs137
theorem rr19211921 : Covers (19211921^3) rs19211921 := PowerfulCRT.product (m:=140233^3) (n:=137^3) (by decide) (by decide) co19211921 rr140233 rr137
private theorem co27064969 : (140233^3).Coprime (193^3) := by decide +kernel
def rs27064969 : List ℕ := combine (140233^3) (193^3) co27064969 rs140233 rs193
theorem rr27064969 : Covers (27064969^3) rs27064969 := PowerfulCRT.product (m:=140233^3) (n:=193^3) (by decide) (by decide) co27064969 rr140233 rr193
private theorem co32674289 : (140233^3).Coprime (233^3) := by decide +kernel
def rs32674289 : List ℕ := combine (140233^3) (233^3) co32674289 rs140233 rs233
theorem rr32674289 : Covers (32674289^3) rs32674289 := PowerfulCRT.product (m:=140233^3) (n:=233^3) (by decide) (by decide) co32674289 rr140233 rr233
private theorem co33796153 : (140233^3).Coprime (241^3) := by decide +kernel
def rs33796153 : List ℕ := combine (140233^3) (241^3) co33796153 rs140233 rs241
theorem rr33796153 : Covers (33796153^3) rs33796153 := PowerfulCRT.product (m:=140233^3) (n:=241^3) (by decide) (by decide) co33796153 rr140233 rr241
private theorem co36039881 : (140233^3).Coprime (257^3) := by decide +kernel
def rs36039881 : List ℕ := combine (140233^3) (257^3) co36039881 rs140233 rs257
theorem rr36039881 : Covers (36039881^3) rs36039881 := PowerfulCRT.product (m:=140233^3) (n:=257^3) (by decide) (by decide) co36039881 rr140233 rr257
private theorem co39405473 : (140233^3).Coprime (281^3) := by decide +kernel
def rs39405473 : List ℕ := combine (140233^3) (281^3) co39405473 rs140233 rs281
theorem rr39405473 : Covers (39405473^3) rs39405473 := PowerfulCRT.product (m:=140233^3) (n:=281^3) (by decide) (by decide) co39405473 rr140233 rr281
private theorem co43892929 : (140233^3).Coprime (313^3) := by decide +kernel
def rs43892929 : List ℕ := combine (140233^3) (313^3) co43892929 rs140233 rs313
theorem rr43892929 : Covers (43892929^3) rs43892929 := PowerfulCRT.product (m:=140233^3) (n:=313^3) (by decide) (by decide) co43892929 rr140233 rr313
private theorem co47258521 : (140233^3).Coprime (337^3) := by decide +kernel
def rs47258521 : List ℕ := combine (140233^3) (337^3) co47258521 rs140233 rs337
theorem rr47258521 : Covers (47258521^3) rs47258521 := PowerfulCRT.product (m:=140233^3) (n:=337^3) (by decide) (by decide) co47258521 rr140233 rr337
private theorem co49502249 : (140233^3).Coprime (353^3) := by decide +kernel
def rs49502249 : List ℕ := combine (140233^3) (353^3) co49502249 rs140233 rs353
theorem rr49502249 : Covers (49502249^3) rs49502249 := PowerfulCRT.product (m:=140233^3) (n:=353^3) (by decide) (by decide) co49502249 rr140233 rr353
private theorem co56233433 : (140233^3).Coprime (401^3) := by decide +kernel
def rs56233433 : List ℕ := combine (140233^3) (401^3) co56233433 rs140233 rs401
theorem rr56233433 : Covers (56233433^3) rs56233433 := PowerfulCRT.product (m:=140233^3) (n:=401^3) (by decide) (by decide) co56233433 rr140233 rr401
private theorem co57355297 : (140233^3).Coprime (409^3) := by decide +kernel
def rs57355297 : List ℕ := combine (140233^3) (409^3) co57355297 rs140233 rs409
theorem rr57355297 : Covers (57355297^3) rs57355297 := PowerfulCRT.product (m:=140233^3) (n:=409^3) (by decide) (by decide) co57355297 rr140233 rr409
private theorem co60720889 : (140233^3).Coprime (433^3) := by decide +kernel
def rs60720889 : List ℕ := combine (140233^3) (433^3) co60720889 rs140233 rs433
theorem rr60720889 : Covers (60720889^3) rs60720889 := PowerfulCRT.product (m:=140233^3) (n:=433^3) (by decide) (by decide) co60720889 rr140233 rr433
private theorem co62964617 : (140233^3).Coprime (449^3) := by decide +kernel
def rs62964617 : List ℕ := combine (140233^3) (449^3) co62964617 rs140233 rs449
theorem rr62964617 : Covers (62964617^3) rs62964617 := PowerfulCRT.product (m:=140233^3) (n:=449^3) (by decide) (by decide) co62964617 rr140233 rr449
private theorem co170017 : (1241^3).Coprime (137^3) := by decide +kernel
def rs170017 : List ℕ := combine (1241^3) (137^3) co170017 rs1241 rs137
theorem rr170017 : Covers (170017^3) rs170017 := PowerfulCRT.product (m:=1241^3) (n:=137^3) (by decide) (by decide) co170017 rr1241 rr137
private theorem co32813281 : (170017^3).Coprime (193^3) := by decide +kernel
def rs32813281 : List ℕ := combine (170017^3) (193^3) co32813281 rs170017 rs193
theorem rr32813281 : Covers (32813281^3) rs32813281 := PowerfulCRT.product (m:=170017^3) (n:=193^3) (by decide) (by decide) co32813281 rr170017 rr193
private theorem co39613961 : (170017^3).Coprime (233^3) := by decide +kernel
def rs39613961 : List ℕ := combine (170017^3) (233^3) co39613961 rs170017 rs233
theorem rr39613961 : Covers (39613961^3) rs39613961 := PowerfulCRT.product (m:=170017^3) (n:=233^3) (by decide) (by decide) co39613961 rr170017 rr233
private theorem co40974097 : (170017^3).Coprime (241^3) := by decide +kernel
def rs40974097 : List ℕ := combine (170017^3) (241^3) co40974097 rs170017 rs241
theorem rr40974097 : Covers (40974097^3) rs40974097 := PowerfulCRT.product (m:=170017^3) (n:=241^3) (by decide) (by decide) co40974097 rr170017 rr241
private theorem co43694369 : (170017^3).Coprime (257^3) := by decide +kernel
def rs43694369 : List ℕ := combine (170017^3) (257^3) co43694369 rs170017 rs257
theorem rr43694369 : Covers (43694369^3) rs43694369 := PowerfulCRT.product (m:=170017^3) (n:=257^3) (by decide) (by decide) co43694369 rr170017 rr257
private theorem co47774777 : (170017^3).Coprime (281^3) := by decide +kernel
def rs47774777 : List ℕ := combine (170017^3) (281^3) co47774777 rs170017 rs281
theorem rr47774777 : Covers (47774777^3) rs47774777 := PowerfulCRT.product (m:=170017^3) (n:=281^3) (by decide) (by decide) co47774777 rr170017 rr281
private theorem co53215321 : (170017^3).Coprime (313^3) := by decide +kernel
def rs53215321 : List ℕ := combine (170017^3) (313^3) co53215321 rs170017 rs313
theorem rr53215321 : Covers (53215321^3) rs53215321 := PowerfulCRT.product (m:=170017^3) (n:=313^3) (by decide) (by decide) co53215321 rr170017 rr313
private theorem co57295729 : (170017^3).Coprime (337^3) := by decide +kernel
def rs57295729 : List ℕ := combine (170017^3) (337^3) co57295729 rs170017 rs337
theorem rr57295729 : Covers (57295729^3) rs57295729 := PowerfulCRT.product (m:=170017^3) (n:=337^3) (by decide) (by decide) co57295729 rr170017 rr337
private theorem co60016001 : (170017^3).Coprime (353^3) := by decide +kernel
def rs60016001 : List ℕ := combine (170017^3) (353^3) co60016001 rs170017 rs353
theorem rr60016001 : Covers (60016001^3) rs60016001 := PowerfulCRT.product (m:=170017^3) (n:=353^3) (by decide) (by decide) co60016001 rr170017 rr353
private theorem co68176817 : (170017^3).Coprime (401^3) := by decide +kernel
def rs68176817 : List ℕ := combine (170017^3) (401^3) co68176817 rs170017 rs401
theorem rr68176817 : Covers (68176817^3) rs68176817 := PowerfulCRT.product (m:=170017^3) (n:=401^3) (by decide) (by decide) co68176817 rr170017 rr401
private theorem co69536953 : (170017^3).Coprime (409^3) := by decide +kernel
def rs69536953 : List ℕ := combine (170017^3) (409^3) co69536953 rs170017 rs409
theorem rr69536953 : Covers (69536953^3) rs69536953 := PowerfulCRT.product (m:=170017^3) (n:=409^3) (by decide) (by decide) co69536953 rr170017 rr409
private theorem co239513 : (1241^3).Coprime (193^3) := by decide +kernel
def rs239513 : List ℕ := combine (1241^3) (193^3) co239513 rs1241 rs193
theorem rr239513 : Covers (239513^3) rs239513 := PowerfulCRT.product (m:=1241^3) (n:=193^3) (by decide) (by decide) co239513 rr1241 rr193
private theorem co55806529 : (239513^3).Coprime (233^3) := by decide +kernel
def rs55806529 : List ℕ := combine (239513^3) (233^3) co55806529 rs239513 rs233
theorem rr55806529 : Covers (55806529^3) rs55806529 := PowerfulCRT.product (m:=239513^3) (n:=233^3) (by decide) (by decide) co55806529 rr239513 rr233
private theorem co57722633 : (239513^3).Coprime (241^3) := by decide +kernel
def rs57722633 : List ℕ := combine (239513^3) (241^3) co57722633 rs239513 rs241
theorem rr57722633 : Covers (57722633^3) rs57722633 := PowerfulCRT.product (m:=239513^3) (n:=241^3) (by decide) (by decide) co57722633 rr239513 rr241
private theorem co61554841 : (239513^3).Coprime (257^3) := by decide +kernel
def rs61554841 : List ℕ := combine (239513^3) (257^3) co61554841 rs239513 rs257
theorem rr61554841 : Covers (61554841^3) rs61554841 := PowerfulCRT.product (m:=239513^3) (n:=257^3) (by decide) (by decide) co61554841 rr239513 rr257
private theorem co67303153 : (239513^3).Coprime (281^3) := by decide +kernel
def rs67303153 : List ℕ := combine (239513^3) (281^3) co67303153 rs239513 rs281
theorem rr67303153 : Covers (67303153^3) rs67303153 := PowerfulCRT.product (m:=239513^3) (n:=281^3) (by decide) (by decide) co67303153 rr239513 rr281
private theorem co74967569 : (239513^3).Coprime (313^3) := by decide +kernel
def rs74967569 : List ℕ := combine (239513^3) (313^3) co74967569 rs239513 rs313
theorem rr74967569 : Covers (74967569^3) rs74967569 := PowerfulCRT.product (m:=239513^3) (n:=313^3) (by decide) (by decide) co74967569 rr239513 rr313
private theorem co80715881 : (239513^3).Coprime (337^3) := by decide +kernel
def rs80715881 : List ℕ := combine (239513^3) (337^3) co80715881 rs239513 rs337
theorem rr80715881 : Covers (80715881^3) rs80715881 := PowerfulCRT.product (m:=239513^3) (n:=337^3) (by decide) (by decide) co80715881 rr239513 rr337
private theorem co289153 : (1241^3).Coprime (233^3) := by decide +kernel
def rs289153 : List ℕ := combine (1241^3) (233^3) co289153 rs1241 rs233
theorem rr289153 : Covers (289153^3) rs289153 := PowerfulCRT.product (m:=1241^3) (n:=233^3) (by decide) (by decide) co289153 rr1241 rr233
private theorem co69685873 : (289153^3).Coprime (241^3) := by decide +kernel
def rs69685873 : List ℕ := combine (289153^3) (241^3) co69685873 rs289153 rs241
theorem rr69685873 : Covers (69685873^3) rs69685873 := PowerfulCRT.product (m:=289153^3) (n:=241^3) (by decide) (by decide) co69685873 rr289153 rr241
private theorem co74312321 : (289153^3).Coprime (257^3) := by decide +kernel
def rs74312321 : List ℕ := combine (289153^3) (257^3) co74312321 rs289153 rs257
theorem rr74312321 : Covers (74312321^3) rs74312321 := PowerfulCRT.product (m:=289153^3) (n:=257^3) (by decide) (by decide) co74312321 rr289153 rr257
private theorem co81251993 : (289153^3).Coprime (281^3) := by decide +kernel
def rs81251993 : List ℕ := combine (289153^3) (281^3) co81251993 rs289153 rs281
theorem rr81251993 : Covers (81251993^3) rs81251993 := PowerfulCRT.product (m:=289153^3) (n:=281^3) (by decide) (by decide) co81251993 rr289153 rr281
private theorem co90504889 : (289153^3).Coprime (313^3) := by decide +kernel
def rs90504889 : List ℕ := combine (289153^3) (313^3) co90504889 rs289153 rs313
theorem rr90504889 : Covers (90504889^3) rs90504889 := PowerfulCRT.product (m:=289153^3) (n:=313^3) (by decide) (by decide) co90504889 rr289153 rr313
private theorem co299081 : (1241^3).Coprime (241^3) := by decide +kernel
def rs299081 : List ℕ := combine (1241^3) (241^3) co299081 rs1241 rs241
theorem rr299081 : Covers (299081^3) rs299081 := PowerfulCRT.product (m:=1241^3) (n:=241^3) (by decide) (by decide) co299081 rr1241 rr241
private theorem co76863817 : (299081^3).Coprime (257^3) := by decide +kernel
def rs76863817 : List ℕ := combine (299081^3) (257^3) co76863817 rs299081 rs257
theorem rr76863817 : Covers (76863817^3) rs76863817 := PowerfulCRT.product (m:=299081^3) (n:=257^3) (by decide) (by decide) co76863817 rr299081 rr257
private theorem co84041761 : (299081^3).Coprime (281^3) := by decide +kernel
def rs84041761 : List ℕ := combine (299081^3) (281^3) co84041761 rs299081 rs281
theorem rr84041761 : Covers (84041761^3) rs84041761 := PowerfulCRT.product (m:=299081^3) (n:=281^3) (by decide) (by decide) co84041761 rr299081 rr281
private theorem co318937 : (1241^3).Coprime (257^3) := by decide +kernel
def rs318937 : List ℕ := combine (1241^3) (257^3) co318937 rs1241 rs257
theorem rr318937 : Covers (318937^3) rs318937 := PowerfulCRT.product (m:=1241^3) (n:=257^3) (by decide) (by decide) co318937 rr1241 rr257
private theorem co89621297 : (318937^3).Coprime (281^3) := by decide +kernel
def rs89621297 : List ℕ := combine (318937^3) (281^3) co89621297 rs318937 rs281
theorem rr89621297 : Covers (89621297^3) rs89621297 := PowerfulCRT.product (m:=318937^3) (n:=281^3) (by decide) (by decide) co89621297 rr318937 rr281
private theorem co1513 : (17^3).Coprime (89^3) := by decide +kernel
def rs1513 : List ℕ := combine (17^3) (89^3) co1513 rs17 rs89
theorem rr1513 : Covers (1513^3) rs1513 := PowerfulCRT.product (m:=17^3) (n:=89^3) (by decide) (by decide) co1513 rr17 rr89
private theorem co146761 : (1513^3).Coprime (97^3) := by decide +kernel
def rs146761 : List ℕ := combine (1513^3) (97^3) co146761 rs1513 rs97
theorem rr146761 : Covers (146761^3) rs146761 := PowerfulCRT.product (m:=1513^3) (n:=97^3) (by decide) (by decide) co146761 rr1513 rr97
private theorem co16583993 : (146761^3).Coprime (113^3) := by decide +kernel
def rs16583993 : List ℕ := combine (146761^3) (113^3) co16583993 rs146761 rs113
theorem rr16583993 : Covers (16583993^3) rs16583993 := PowerfulCRT.product (m:=146761^3) (n:=113^3) (by decide) (by decide) co16583993 rr146761 rr113
private theorem co20106257 : (146761^3).Coprime (137^3) := by decide +kernel
def rs20106257 : List ℕ := combine (146761^3) (137^3) co20106257 rs146761 rs137
theorem rr20106257 : Covers (20106257^3) rs20106257 := PowerfulCRT.product (m:=146761^3) (n:=137^3) (by decide) (by decide) co20106257 rr146761 rr137
private theorem co28324873 : (146761^3).Coprime (193^3) := by decide +kernel
def rs28324873 : List ℕ := combine (146761^3) (193^3) co28324873 rs146761 rs193
theorem rr28324873 : Covers (28324873^3) rs28324873 := PowerfulCRT.product (m:=146761^3) (n:=193^3) (by decide) (by decide) co28324873 rr146761 rr193
private theorem co34195313 : (146761^3).Coprime (233^3) := by decide +kernel
def rs34195313 : List ℕ := combine (146761^3) (233^3) co34195313 rs146761 rs233
theorem rr34195313 : Covers (34195313^3) rs34195313 := PowerfulCRT.product (m:=146761^3) (n:=233^3) (by decide) (by decide) co34195313 rr146761 rr233
private theorem co35369401 : (146761^3).Coprime (241^3) := by decide +kernel
def rs35369401 : List ℕ := combine (146761^3) (241^3) co35369401 rs146761 rs241
theorem rr35369401 : Covers (35369401^3) rs35369401 := PowerfulCRT.product (m:=146761^3) (n:=241^3) (by decide) (by decide) co35369401 rr146761 rr241
private theorem co37717577 : (146761^3).Coprime (257^3) := by decide +kernel
def rs37717577 : List ℕ := combine (146761^3) (257^3) co37717577 rs146761 rs257
theorem rr37717577 : Covers (37717577^3) rs37717577 := PowerfulCRT.product (m:=146761^3) (n:=257^3) (by decide) (by decide) co37717577 rr146761 rr257
private theorem co41239841 : (146761^3).Coprime (281^3) := by decide +kernel
def rs41239841 : List ℕ := combine (146761^3) (281^3) co41239841 rs146761 rs281
theorem rr41239841 : Covers (41239841^3) rs41239841 := PowerfulCRT.product (m:=146761^3) (n:=281^3) (by decide) (by decide) co41239841 rr146761 rr281
private theorem co45936193 : (146761^3).Coprime (313^3) := by decide +kernel
def rs45936193 : List ℕ := combine (146761^3) (313^3) co45936193 rs146761 rs313
theorem rr45936193 : Covers (45936193^3) rs45936193 := PowerfulCRT.product (m:=146761^3) (n:=313^3) (by decide) (by decide) co45936193 rr146761 rr313
private theorem co49458457 : (146761^3).Coprime (337^3) := by decide +kernel
def rs49458457 : List ℕ := combine (146761^3) (337^3) co49458457 rs146761 rs337
theorem rr49458457 : Covers (49458457^3) rs49458457 := PowerfulCRT.product (m:=146761^3) (n:=337^3) (by decide) (by decide) co49458457 rr146761 rr337
private theorem co51806633 : (146761^3).Coprime (353^3) := by decide +kernel
def rs51806633 : List ℕ := combine (146761^3) (353^3) co51806633 rs146761 rs353
theorem rr51806633 : Covers (51806633^3) rs51806633 := PowerfulCRT.product (m:=146761^3) (n:=353^3) (by decide) (by decide) co51806633 rr146761 rr353
private theorem co58851161 : (146761^3).Coprime (401^3) := by decide +kernel
def rs58851161 : List ℕ := combine (146761^3) (401^3) co58851161 rs146761 rs401
theorem rr58851161 : Covers (58851161^3) rs58851161 := PowerfulCRT.product (m:=146761^3) (n:=401^3) (by decide) (by decide) co58851161 rr146761 rr401
private theorem co60025249 : (146761^3).Coprime (409^3) := by decide +kernel
def rs60025249 : List ℕ := combine (146761^3) (409^3) co60025249 rs146761 rs409
theorem rr60025249 : Covers (60025249^3) rs60025249 := PowerfulCRT.product (m:=146761^3) (n:=409^3) (by decide) (by decide) co60025249 rr146761 rr409
private theorem co63547513 : (146761^3).Coprime (433^3) := by decide +kernel
def rs63547513 : List ℕ := combine (146761^3) (433^3) co63547513 rs146761 rs433
theorem rr63547513 : Covers (63547513^3) rs63547513 := PowerfulCRT.product (m:=146761^3) (n:=433^3) (by decide) (by decide) co63547513 rr146761 rr433
private theorem co170969 : (1513^3).Coprime (113^3) := by decide +kernel
def rs170969 : List ℕ := combine (1513^3) (113^3) co170969 rs1513 rs113
theorem rr170969 : Covers (170969^3) rs170969 := PowerfulCRT.product (m:=1513^3) (n:=113^3) (by decide) (by decide) co170969 rr1513 rr113
private theorem co23422753 : (170969^3).Coprime (137^3) := by decide +kernel
def rs23422753 : List ℕ := combine (170969^3) (137^3) co23422753 rs170969 rs137
theorem rr23422753 : Covers (23422753^3) rs23422753 := PowerfulCRT.product (m:=170969^3) (n:=137^3) (by decide) (by decide) co23422753 rr170969 rr137
private theorem co32997017 : (170969^3).Coprime (193^3) := by decide +kernel
def rs32997017 : List ℕ := combine (170969^3) (193^3) co32997017 rs170969 rs193
theorem rr32997017 : Covers (32997017^3) rs32997017 := PowerfulCRT.product (m:=170969^3) (n:=193^3) (by decide) (by decide) co32997017 rr170969 rr193
private theorem co39835777 : (170969^3).Coprime (233^3) := by decide +kernel
def rs39835777 : List ℕ := combine (170969^3) (233^3) co39835777 rs170969 rs233
theorem rr39835777 : Covers (39835777^3) rs39835777 := PowerfulCRT.product (m:=170969^3) (n:=233^3) (by decide) (by decide) co39835777 rr170969 rr233
private theorem co41203529 : (170969^3).Coprime (241^3) := by decide +kernel
def rs41203529 : List ℕ := combine (170969^3) (241^3) co41203529 rs170969 rs241
theorem rr41203529 : Covers (41203529^3) rs41203529 := PowerfulCRT.product (m:=170969^3) (n:=241^3) (by decide) (by decide) co41203529 rr170969 rr241
private theorem co43939033 : (170969^3).Coprime (257^3) := by decide +kernel
def rs43939033 : List ℕ := combine (170969^3) (257^3) co43939033 rs170969 rs257
theorem rr43939033 : Covers (43939033^3) rs43939033 := PowerfulCRT.product (m:=170969^3) (n:=257^3) (by decide) (by decide) co43939033 rr170969 rr257
private theorem co48042289 : (170969^3).Coprime (281^3) := by decide +kernel
def rs48042289 : List ℕ := combine (170969^3) (281^3) co48042289 rs170969 rs281
theorem rr48042289 : Covers (48042289^3) rs48042289 := PowerfulCRT.product (m:=170969^3) (n:=281^3) (by decide) (by decide) co48042289 rr170969 rr281
private theorem co53513297 : (170969^3).Coprime (313^3) := by decide +kernel
def rs53513297 : List ℕ := combine (170969^3) (313^3) co53513297 rs170969 rs313
theorem rr53513297 : Covers (53513297^3) rs53513297 := PowerfulCRT.product (m:=170969^3) (n:=313^3) (by decide) (by decide) co53513297 rr170969 rr313
private theorem co57616553 : (170969^3).Coprime (337^3) := by decide +kernel
def rs57616553 : List ℕ := combine (170969^3) (337^3) co57616553 rs170969 rs337
theorem rr57616553 : Covers (57616553^3) rs57616553 := PowerfulCRT.product (m:=170969^3) (n:=337^3) (by decide) (by decide) co57616553 rr170969 rr337
private theorem co60352057 : (170969^3).Coprime (353^3) := by decide +kernel
def rs60352057 : List ℕ := combine (170969^3) (353^3) co60352057 rs170969 rs353
theorem rr60352057 : Covers (60352057^3) rs60352057 := PowerfulCRT.product (m:=170969^3) (n:=353^3) (by decide) (by decide) co60352057 rr170969 rr353
private theorem co68558569 : (170969^3).Coprime (401^3) := by decide +kernel
def rs68558569 : List ℕ := combine (170969^3) (401^3) co68558569 rs170969 rs401
theorem rr68558569 : Covers (68558569^3) rs68558569 := PowerfulCRT.product (m:=170969^3) (n:=401^3) (by decide) (by decide) co68558569 rr170969 rr401
private theorem co69926321 : (170969^3).Coprime (409^3) := by decide +kernel
def rs69926321 : List ℕ := combine (170969^3) (409^3) co69926321 rs170969 rs409
theorem rr69926321 : Covers (69926321^3) rs69926321 := PowerfulCRT.product (m:=170969^3) (n:=409^3) (by decide) (by decide) co69926321 rr170969 rr409
private theorem co207281 : (1513^3).Coprime (137^3) := by decide +kernel
def rs207281 : List ℕ := combine (1513^3) (137^3) co207281 rs1513 rs137
theorem rr207281 : Covers (207281^3) rs207281 := PowerfulCRT.product (m:=1513^3) (n:=137^3) (by decide) (by decide) co207281 rr1513 rr137
private theorem co40005233 : (207281^3).Coprime (193^3) := by decide +kernel
def rs40005233 : List ℕ := combine (207281^3) (193^3) co40005233 rs207281 rs193
theorem rr40005233 : Covers (40005233^3) rs40005233 := PowerfulCRT.product (m:=207281^3) (n:=193^3) (by decide) (by decide) co40005233 rr207281 rr193
private theorem co48296473 : (207281^3).Coprime (233^3) := by decide +kernel
def rs48296473 : List ℕ := combine (207281^3) (233^3) co48296473 rs207281 rs233
theorem rr48296473 : Covers (48296473^3) rs48296473 := PowerfulCRT.product (m:=207281^3) (n:=233^3) (by decide) (by decide) co48296473 rr207281 rr233
private theorem co49954721 : (207281^3).Coprime (241^3) := by decide +kernel
def rs49954721 : List ℕ := combine (207281^3) (241^3) co49954721 rs207281 rs241
theorem rr49954721 : Covers (49954721^3) rs49954721 := PowerfulCRT.product (m:=207281^3) (n:=241^3) (by decide) (by decide) co49954721 rr207281 rr241
private theorem co53271217 : (207281^3).Coprime (257^3) := by decide +kernel
def rs53271217 : List ℕ := combine (207281^3) (257^3) co53271217 rs207281 rs257
theorem rr53271217 : Covers (53271217^3) rs53271217 := PowerfulCRT.product (m:=207281^3) (n:=257^3) (by decide) (by decide) co53271217 rr207281 rr257
private theorem co58245961 : (207281^3).Coprime (281^3) := by decide +kernel
def rs58245961 : List ℕ := combine (207281^3) (281^3) co58245961 rs207281 rs281
theorem rr58245961 : Covers (58245961^3) rs58245961 := PowerfulCRT.product (m:=207281^3) (n:=281^3) (by decide) (by decide) co58245961 rr207281 rr281
private theorem co64878953 : (207281^3).Coprime (313^3) := by decide +kernel
def rs64878953 : List ℕ := combine (207281^3) (313^3) co64878953 rs207281 rs313
theorem rr64878953 : Covers (64878953^3) rs64878953 := PowerfulCRT.product (m:=207281^3) (n:=313^3) (by decide) (by decide) co64878953 rr207281 rr313
private theorem co69853697 : (207281^3).Coprime (337^3) := by decide +kernel
def rs69853697 : List ℕ := combine (207281^3) (337^3) co69853697 rs207281 rs337
theorem rr69853697 : Covers (69853697^3) rs69853697 := PowerfulCRT.product (m:=207281^3) (n:=337^3) (by decide) (by decide) co69853697 rr207281 rr337
private theorem co73170193 : (207281^3).Coprime (353^3) := by decide +kernel
def rs73170193 : List ℕ := combine (207281^3) (353^3) co73170193 rs207281 rs353
theorem rr73170193 : Covers (73170193^3) rs73170193 := PowerfulCRT.product (m:=207281^3) (n:=353^3) (by decide) (by decide) co73170193 rr207281 rr353
private theorem co292009 : (1513^3).Coprime (193^3) := by decide +kernel
def rs292009 : List ℕ := combine (1513^3) (193^3) co292009 rs1513 rs193
theorem rr292009 : Covers (292009^3) rs292009 := PowerfulCRT.product (m:=1513^3) (n:=193^3) (by decide) (by decide) co292009 rr1513 rr193
private theorem co68038097 : (292009^3).Coprime (233^3) := by decide +kernel
def rs68038097 : List ℕ := combine (292009^3) (233^3) co68038097 rs292009 rs233
theorem rr68038097 : Covers (68038097^3) rs68038097 := PowerfulCRT.product (m:=292009^3) (n:=233^3) (by decide) (by decide) co68038097 rr292009 rr233
private theorem co70374169 : (292009^3).Coprime (241^3) := by decide +kernel
def rs70374169 : List ℕ := combine (292009^3) (241^3) co70374169 rs292009 rs241
theorem rr70374169 : Covers (70374169^3) rs70374169 := PowerfulCRT.product (m:=292009^3) (n:=241^3) (by decide) (by decide) co70374169 rr292009 rr241
private theorem co75046313 : (292009^3).Coprime (257^3) := by decide +kernel
def rs75046313 : List ℕ := combine (292009^3) (257^3) co75046313 rs292009 rs257
theorem rr75046313 : Covers (75046313^3) rs75046313 := PowerfulCRT.product (m:=292009^3) (n:=257^3) (by decide) (by decide) co75046313 rr292009 rr257
private theorem co82054529 : (292009^3).Coprime (281^3) := by decide +kernel
def rs82054529 : List ℕ := combine (292009^3) (281^3) co82054529 rs292009 rs281
theorem rr82054529 : Covers (82054529^3) rs82054529 := PowerfulCRT.product (m:=292009^3) (n:=281^3) (by decide) (by decide) co82054529 rr292009 rr281
private theorem co91398817 : (292009^3).Coprime (313^3) := by decide +kernel
def rs91398817 : List ℕ := combine (292009^3) (313^3) co91398817 rs292009 rs313
theorem rr91398817 : Covers (91398817^3) rs91398817 := PowerfulCRT.product (m:=292009^3) (n:=313^3) (by decide) (by decide) co91398817 rr292009 rr313
private theorem co352529 : (1513^3).Coprime (233^3) := by decide +kernel
def rs352529 : List ℕ := combine (1513^3) (233^3) co352529 rs1513 rs233
theorem rr352529 : Covers (352529^3) rs352529 := PowerfulCRT.product (m:=1513^3) (n:=233^3) (by decide) (by decide) co352529 rr1513 rr233
private theorem co84959489 : (352529^3).Coprime (241^3) := by decide +kernel
def rs84959489 : List ℕ := combine (352529^3) (241^3) co84959489 rs352529 rs241
theorem rr84959489 : Covers (84959489^3) rs84959489 := PowerfulCRT.product (m:=352529^3) (n:=241^3) (by decide) (by decide) co84959489 rr352529 rr241
private theorem co90599953 : (352529^3).Coprime (257^3) := by decide +kernel
def rs90599953 : List ℕ := combine (352529^3) (257^3) co90599953 rs352529 rs257
theorem rr90599953 : Covers (90599953^3) rs90599953 := PowerfulCRT.product (m:=352529^3) (n:=257^3) (by decide) (by decide) co90599953 rr352529 rr257
private theorem co99060649 : (352529^3).Coprime (281^3) := by decide +kernel
def rs99060649 : List ℕ := combine (352529^3) (281^3) co99060649 rs352529 rs281
theorem rr99060649 : Covers (99060649^3) rs99060649 := PowerfulCRT.product (m:=352529^3) (n:=281^3) (by decide) (by decide) co99060649 rr352529 rr281
private theorem co364633 : (1513^3).Coprime (241^3) := by decide +kernel
def rs364633 : List ℕ := combine (1513^3) (241^3) co364633 rs1513 rs241
theorem rr364633 : Covers (364633^3) rs364633 := PowerfulCRT.product (m:=1513^3) (n:=241^3) (by decide) (by decide) co364633 rr1513 rr241
private theorem co93710681 : (364633^3).Coprime (257^3) := by decide +kernel
def rs93710681 : List ℕ := combine (364633^3) (257^3) co93710681 rs364633 rs257
theorem rr93710681 : Covers (93710681^3) rs93710681 := PowerfulCRT.product (m:=364633^3) (n:=257^3) (by decide) (by decide) co93710681 rr364633 rr257
private theorem co102461873 : (364633^3).Coprime (281^3) := by decide +kernel
def rs102461873 : List ℕ := combine (364633^3) (281^3) co102461873 rs364633 rs281
theorem rr102461873 : Covers (102461873^3) rs102461873 := PowerfulCRT.product (m:=364633^3) (n:=281^3) (by decide) (by decide) co102461873 rr364633 rr281
private theorem co1649 : (17^3).Coprime (97^3) := by decide +kernel
def rs1649 : List ℕ := combine (17^3) (97^3) co1649 rs17 rs97
theorem rr1649 : Covers (1649^3) rs1649 := PowerfulCRT.product (m:=17^3) (n:=97^3) (by decide) (by decide) co1649 rr17 rr97
private theorem co186337 : (1649^3).Coprime (113^3) := by decide +kernel
def rs186337 : List ℕ := combine (1649^3) (113^3) co186337 rs1649 rs113
theorem rr186337 : Covers (186337^3) rs186337 := PowerfulCRT.product (m:=1649^3) (n:=113^3) (by decide) (by decide) co186337 rr1649 rr113
private theorem co25528169 : (186337^3).Coprime (137^3) := by decide +kernel
def rs25528169 : List ℕ := combine (186337^3) (137^3) co25528169 rs186337 rs137
theorem rr25528169 : Covers (25528169^3) rs25528169 := PowerfulCRT.product (m:=186337^3) (n:=137^3) (by decide) (by decide) co25528169 rr186337 rr137
private theorem co35963041 : (186337^3).Coprime (193^3) := by decide +kernel
def rs35963041 : List ℕ := combine (186337^3) (193^3) co35963041 rs186337 rs193
theorem rr35963041 : Covers (35963041^3) rs35963041 := PowerfulCRT.product (m:=186337^3) (n:=193^3) (by decide) (by decide) co35963041 rr186337 rr193
private theorem co43416521 : (186337^3).Coprime (233^3) := by decide +kernel
def rs43416521 : List ℕ := combine (186337^3) (233^3) co43416521 rs186337 rs233
theorem rr43416521 : Covers (43416521^3) rs43416521 := PowerfulCRT.product (m:=186337^3) (n:=233^3) (by decide) (by decide) co43416521 rr186337 rr233
private theorem co44907217 : (186337^3).Coprime (241^3) := by decide +kernel
def rs44907217 : List ℕ := combine (186337^3) (241^3) co44907217 rs186337 rs241
theorem rr44907217 : Covers (44907217^3) rs44907217 := PowerfulCRT.product (m:=186337^3) (n:=241^3) (by decide) (by decide) co44907217 rr186337 rr241
private theorem co47888609 : (186337^3).Coprime (257^3) := by decide +kernel
def rs47888609 : List ℕ := combine (186337^3) (257^3) co47888609 rs186337 rs257
theorem rr47888609 : Covers (47888609^3) rs47888609 := PowerfulCRT.product (m:=186337^3) (n:=257^3) (by decide) (by decide) co47888609 rr186337 rr257
private theorem co52360697 : (186337^3).Coprime (281^3) := by decide +kernel
def rs52360697 : List ℕ := combine (186337^3) (281^3) co52360697 rs186337 rs281
theorem rr52360697 : Covers (52360697^3) rs52360697 := PowerfulCRT.product (m:=186337^3) (n:=281^3) (by decide) (by decide) co52360697 rr186337 rr281
private theorem co58323481 : (186337^3).Coprime (313^3) := by decide +kernel
def rs58323481 : List ℕ := combine (186337^3) (313^3) co58323481 rs186337 rs313
theorem rr58323481 : Covers (58323481^3) rs58323481 := PowerfulCRT.product (m:=186337^3) (n:=313^3) (by decide) (by decide) co58323481 rr186337 rr313
private theorem co62795569 : (186337^3).Coprime (337^3) := by decide +kernel
def rs62795569 : List ℕ := combine (186337^3) (337^3) co62795569 rs186337 rs337
theorem rr62795569 : Covers (62795569^3) rs62795569 := PowerfulCRT.product (m:=186337^3) (n:=337^3) (by decide) (by decide) co62795569 rr186337 rr337
private theorem co65776961 : (186337^3).Coprime (353^3) := by decide +kernel
def rs65776961 : List ℕ := combine (186337^3) (353^3) co65776961 rs186337 rs353
theorem rr65776961 : Covers (65776961^3) rs65776961 := PowerfulCRT.product (m:=186337^3) (n:=353^3) (by decide) (by decide) co65776961 rr186337 rr353
private theorem co225913 : (1649^3).Coprime (137^3) := by decide +kernel
def rs225913 : List ℕ := combine (1649^3) (137^3) co225913 rs1649 rs137
theorem rr225913 : Covers (225913^3) rs225913 := PowerfulCRT.product (m:=1649^3) (n:=137^3) (by decide) (by decide) co225913 rr1649 rr137
private theorem co43601209 : (225913^3).Coprime (193^3) := by decide +kernel
def rs43601209 : List ℕ := combine (225913^3) (193^3) co43601209 rs225913 rs193
theorem rr43601209 : Covers (43601209^3) rs43601209 := PowerfulCRT.product (m:=225913^3) (n:=193^3) (by decide) (by decide) co43601209 rr225913 rr193
private theorem co52637729 : (225913^3).Coprime (233^3) := by decide +kernel
def rs52637729 : List ℕ := combine (225913^3) (233^3) co52637729 rs225913 rs233
theorem rr52637729 : Covers (52637729^3) rs52637729 := PowerfulCRT.product (m:=225913^3) (n:=233^3) (by decide) (by decide) co52637729 rr225913 rr233
private theorem co54445033 : (225913^3).Coprime (241^3) := by decide +kernel
def rs54445033 : List ℕ := combine (225913^3) (241^3) co54445033 rs225913 rs241
theorem rr54445033 : Covers (54445033^3) rs54445033 := PowerfulCRT.product (m:=225913^3) (n:=241^3) (by decide) (by decide) co54445033 rr225913 rr241
private theorem co58059641 : (225913^3).Coprime (257^3) := by decide +kernel
def rs58059641 : List ℕ := combine (225913^3) (257^3) co58059641 rs225913 rs257
theorem rr58059641 : Covers (58059641^3) rs58059641 := PowerfulCRT.product (m:=225913^3) (n:=257^3) (by decide) (by decide) co58059641 rr225913 rr257
private theorem co63481553 : (225913^3).Coprime (281^3) := by decide +kernel
def rs63481553 : List ℕ := combine (225913^3) (281^3) co63481553 rs225913 rs281
theorem rr63481553 : Covers (63481553^3) rs63481553 := PowerfulCRT.product (m:=225913^3) (n:=281^3) (by decide) (by decide) co63481553 rr225913 rr281
private theorem co70710769 : (225913^3).Coprime (313^3) := by decide +kernel
def rs70710769 : List ℕ := combine (225913^3) (313^3) co70710769 rs225913 rs313
theorem rr70710769 : Covers (70710769^3) rs70710769 := PowerfulCRT.product (m:=225913^3) (n:=313^3) (by decide) (by decide) co70710769 rr225913 rr313
private theorem co76132681 : (225913^3).Coprime (337^3) := by decide +kernel
def rs76132681 : List ℕ := combine (225913^3) (337^3) co76132681 rs225913 rs337
theorem rr76132681 : Covers (76132681^3) rs76132681 := PowerfulCRT.product (m:=225913^3) (n:=337^3) (by decide) (by decide) co76132681 rr225913 rr337
private theorem co79747289 : (225913^3).Coprime (353^3) := by decide +kernel
def rs79747289 : List ℕ := combine (225913^3) (353^3) co79747289 rs225913 rs353
theorem rr79747289 : Covers (79747289^3) rs79747289 := PowerfulCRT.product (m:=225913^3) (n:=353^3) (by decide) (by decide) co79747289 rr225913 rr353
private theorem co318257 : (1649^3).Coprime (193^3) := by decide +kernel
def rs318257 : List ℕ := combine (1649^3) (193^3) co318257 rs1649 rs193
theorem rr318257 : Covers (318257^3) rs318257 := PowerfulCRT.product (m:=1649^3) (n:=193^3) (by decide) (by decide) co318257 rr1649 rr193
private theorem co74153881 : (318257^3).Coprime (233^3) := by decide +kernel
def rs74153881 : List ℕ := combine (318257^3) (233^3) co74153881 rs318257 rs233
theorem rr74153881 : Covers (74153881^3) rs74153881 := PowerfulCRT.product (m:=318257^3) (n:=233^3) (by decide) (by decide) co74153881 rr318257 rr233
private theorem co76699937 : (318257^3).Coprime (241^3) := by decide +kernel
def rs76699937 : List ℕ := combine (318257^3) (241^3) co76699937 rs318257 rs241
theorem rr76699937 : Covers (76699937^3) rs76699937 := PowerfulCRT.product (m:=318257^3) (n:=241^3) (by decide) (by decide) co76699937 rr318257 rr241
private theorem co81792049 : (318257^3).Coprime (257^3) := by decide +kernel
def rs81792049 : List ℕ := combine (318257^3) (257^3) co81792049 rs318257 rs257
theorem rr81792049 : Covers (81792049^3) rs81792049 := PowerfulCRT.product (m:=318257^3) (n:=257^3) (by decide) (by decide) co81792049 rr318257 rr257
private theorem co89430217 : (318257^3).Coprime (281^3) := by decide +kernel
def rs89430217 : List ℕ := combine (318257^3) (281^3) co89430217 rs318257 rs281
theorem rr89430217 : Covers (89430217^3) rs89430217 := PowerfulCRT.product (m:=318257^3) (n:=281^3) (by decide) (by decide) co89430217 rr318257 rr281
private theorem co384217 : (1649^3).Coprime (233^3) := by decide +kernel
def rs384217 : List ℕ := combine (1649^3) (233^3) co384217 rs1649 rs233
theorem rr384217 : Covers (384217^3) rs384217 := PowerfulCRT.product (m:=1649^3) (n:=233^3) (by decide) (by decide) co384217 rr1649 rr233
private theorem co92596297 : (384217^3).Coprime (241^3) := by decide +kernel
def rs92596297 : List ℕ := combine (384217^3) (241^3) co92596297 rs384217 rs241
theorem rr92596297 : Covers (92596297^3) rs92596297 := PowerfulCRT.product (m:=384217^3) (n:=241^3) (by decide) (by decide) co92596297 rr384217 rr241
private theorem co98743769 : (384217^3).Coprime (257^3) := by decide +kernel
def rs98743769 : List ℕ := combine (384217^3) (257^3) co98743769 rs384217 rs257
theorem rr98743769 : Covers (98743769^3) rs98743769 := PowerfulCRT.product (m:=384217^3) (n:=257^3) (by decide) (by decide) co98743769 rr384217 rr257
private theorem co397409 : (1649^3).Coprime (241^3) := by decide +kernel
def rs397409 : List ℕ := combine (1649^3) (241^3) co397409 rs1649 rs241
theorem rr397409 : Covers (397409^3) rs397409 := PowerfulCRT.product (m:=1649^3) (n:=241^3) (by decide) (by decide) co397409 rr1649 rr241
private theorem co102134113 : (397409^3).Coprime (257^3) := by decide +kernel
def rs102134113 : List ℕ := combine (397409^3) (257^3) co102134113 rs397409 rs257
theorem rr102134113 : Covers (102134113^3) rs102134113 := PowerfulCRT.product (m:=397409^3) (n:=257^3) (by decide) (by decide) co102134113 rr397409 rr257
private theorem co1921 : (17^3).Coprime (113^3) := by decide +kernel
def rs1921 : List ℕ := combine (17^3) (113^3) co1921 rs17 rs113
theorem rr1921 : Covers (1921^3) rs1921 := PowerfulCRT.product (m:=17^3) (n:=113^3) (by decide) (by decide) co1921 rr17 rr113
private theorem co263177 : (1921^3).Coprime (137^3) := by decide +kernel
def rs263177 : List ℕ := combine (1921^3) (137^3) co263177 rs1921 rs137
theorem rr263177 : Covers (263177^3) rs263177 := PowerfulCRT.product (m:=1921^3) (n:=137^3) (by decide) (by decide) co263177 rr1921 rr137
private theorem co50793161 : (263177^3).Coprime (193^3) := by decide +kernel
def rs50793161 : List ℕ := combine (263177^3) (193^3) co50793161 rs263177 rs193
theorem rr50793161 : Covers (50793161^3) rs50793161 := PowerfulCRT.product (m:=263177^3) (n:=193^3) (by decide) (by decide) co50793161 rr263177 rr193
private theorem co61320241 : (263177^3).Coprime (233^3) := by decide +kernel
def rs61320241 : List ℕ := combine (263177^3) (233^3) co61320241 rs263177 rs233
theorem rr61320241 : Covers (61320241^3) rs61320241 := PowerfulCRT.product (m:=263177^3) (n:=233^3) (by decide) (by decide) co61320241 rr263177 rr233
private theorem co63425657 : (263177^3).Coprime (241^3) := by decide +kernel
def rs63425657 : List ℕ := combine (263177^3) (241^3) co63425657 rs263177 rs241
theorem rr63425657 : Covers (63425657^3) rs63425657 := PowerfulCRT.product (m:=263177^3) (n:=241^3) (by decide) (by decide) co63425657 rr263177 rr241
private theorem co67636489 : (263177^3).Coprime (257^3) := by decide +kernel
def rs67636489 : List ℕ := combine (263177^3) (257^3) co67636489 rs263177 rs257
theorem rr67636489 : Covers (67636489^3) rs67636489 := PowerfulCRT.product (m:=263177^3) (n:=257^3) (by decide) (by decide) co67636489 rr263177 rr257
private theorem co73952737 : (263177^3).Coprime (281^3) := by decide +kernel
def rs73952737 : List ℕ := combine (263177^3) (281^3) co73952737 rs263177 rs281
theorem rr73952737 : Covers (73952737^3) rs73952737 := PowerfulCRT.product (m:=263177^3) (n:=281^3) (by decide) (by decide) co73952737 rr263177 rr281
private theorem co82374401 : (263177^3).Coprime (313^3) := by decide +kernel
def rs82374401 : List ℕ := combine (263177^3) (313^3) co82374401 rs263177 rs313
theorem rr82374401 : Covers (82374401^3) rs82374401 := PowerfulCRT.product (m:=263177^3) (n:=313^3) (by decide) (by decide) co82374401 rr263177 rr313
private theorem co370753 : (1921^3).Coprime (193^3) := by decide +kernel
def rs370753 : List ℕ := combine (1921^3) (193^3) co370753 rs1921 rs193
theorem rr370753 : Covers (370753^3) rs370753 := PowerfulCRT.product (m:=1921^3) (n:=193^3) (by decide) (by decide) co370753 rr1921 rr193
private theorem co86385449 : (370753^3).Coprime (233^3) := by decide +kernel
def rs86385449 : List ℕ := combine (370753^3) (233^3) co86385449 rs370753 rs233
theorem rr86385449 : Covers (86385449^3) rs86385449 := PowerfulCRT.product (m:=370753^3) (n:=233^3) (by decide) (by decide) co86385449 rr370753 rr233
private theorem co89351473 : (370753^3).Coprime (241^3) := by decide +kernel
def rs89351473 : List ℕ := combine (370753^3) (241^3) co89351473 rs370753 rs241
theorem rr89351473 : Covers (89351473^3) rs89351473 := PowerfulCRT.product (m:=370753^3) (n:=241^3) (by decide) (by decide) co89351473 rr370753 rr241
private theorem co95283521 : (370753^3).Coprime (257^3) := by decide +kernel
def rs95283521 : List ℕ := combine (370753^3) (257^3) co95283521 rs370753 rs257
theorem rr95283521 : Covers (95283521^3) rs95283521 := PowerfulCRT.product (m:=370753^3) (n:=257^3) (by decide) (by decide) co95283521 rr370753 rr257
private theorem co447593 : (1921^3).Coprime (233^3) := by decide +kernel
def rs447593 : List ℕ := combine (1921^3) (233^3) co447593 rs1921 rs233
theorem rr447593 : Covers (447593^3) rs447593 := PowerfulCRT.product (m:=1921^3) (n:=233^3) (by decide) (by decide) co447593 rr1921 rr233
private theorem co107869913 : (447593^3).Coprime (241^3) := by decide +kernel
def rs107869913 : List ℕ := combine (447593^3) (241^3) co107869913 rs447593 rs241
theorem rr107869913 : Covers (107869913^3) rs107869913 := PowerfulCRT.product (m:=447593^3) (n:=241^3) (by decide) (by decide) co107869913 rr447593 rr241
private theorem co2329 : (17^3).Coprime (137^3) := by decide +kernel
def rs2329 : List ℕ := combine (17^3) (137^3) co2329 rs17 rs137
theorem rr2329 : Covers (2329^3) rs2329 := PowerfulCRT.product (m:=17^3) (n:=137^3) (by decide) (by decide) co2329 rr17 rr137
private theorem co449497 : (2329^3).Coprime (193^3) := by decide +kernel
def rs449497 : List ℕ := combine (2329^3) (193^3) co449497 rs2329 rs193
theorem rr449497 : Covers (449497^3) rs449497 := PowerfulCRT.product (m:=2329^3) (n:=193^3) (by decide) (by decide) co449497 rr2329 rr193
private theorem co104732801 : (449497^3).Coprime (233^3) := by decide +kernel
def rs104732801 : List ℕ := combine (449497^3) (233^3) co104732801 rs449497 rs233
theorem rr104732801 : Covers (104732801^3) rs104732801 := PowerfulCRT.product (m:=449497^3) (n:=233^3) (by decide) (by decide) co104732801 rr449497 rr233
private theorem co108328777 : (449497^3).Coprime (241^3) := by decide +kernel
def rs108328777 : List ℕ := combine (449497^3) (241^3) co108328777 rs449497 rs241
theorem rr108328777 : Covers (108328777^3) rs108328777 := PowerfulCRT.product (m:=449497^3) (n:=241^3) (by decide) (by decide) co108328777 rr449497 rr241
private theorem co2993 : (41^3).Coprime (73^3) := by decide +kernel
def rs2993 : List ℕ := combine (41^3) (73^3) co2993 rs41 rs73
theorem rr2993 : Covers (2993^3) rs2993 := PowerfulCRT.product (m:=41^3) (n:=73^3) (by decide) (by decide) co2993 rr41 rr73
private theorem co266377 : (2993^3).Coprime (89^3) := by decide +kernel
def rs266377 : List ℕ := combine (2993^3) (89^3) co266377 rs2993 rs89
theorem rr266377 : Covers (266377^3) rs266377 := PowerfulCRT.product (m:=2993^3) (n:=89^3) (by decide) (by decide) co266377 rr2993 rr89
private theorem co25838569 : (266377^3).Coprime (97^3) := by decide +kernel
def rs25838569 : List ℕ := combine (266377^3) (97^3) co25838569 rs266377 rs97
theorem rr25838569 : Covers (25838569^3) rs25838569 := PowerfulCRT.product (m:=266377^3) (n:=97^3) (by decide) (by decide) co25838569 rr266377 rr97
private theorem co30100601 : (266377^3).Coprime (113^3) := by decide +kernel
def rs30100601 : List ℕ := combine (266377^3) (113^3) co30100601 rs266377 rs113
theorem rr30100601 : Covers (30100601^3) rs30100601 := PowerfulCRT.product (m:=266377^3) (n:=113^3) (by decide) (by decide) co30100601 rr266377 rr113
private theorem co36493649 : (266377^3).Coprime (137^3) := by decide +kernel
def rs36493649 : List ℕ := combine (266377^3) (137^3) co36493649 rs266377 rs137
theorem rr36493649 : Covers (36493649^3) rs36493649 := PowerfulCRT.product (m:=266377^3) (n:=137^3) (by decide) (by decide) co36493649 rr266377 rr137
private theorem co51410761 : (266377^3).Coprime (193^3) := by decide +kernel
def rs51410761 : List ℕ := combine (266377^3) (193^3) co51410761 rs266377 rs193
theorem rr51410761 : Covers (51410761^3) rs51410761 := PowerfulCRT.product (m:=266377^3) (n:=193^3) (by decide) (by decide) co51410761 rr266377 rr193
private theorem co62065841 : (266377^3).Coprime (233^3) := by decide +kernel
def rs62065841 : List ℕ := combine (266377^3) (233^3) co62065841 rs266377 rs233
theorem rr62065841 : Covers (62065841^3) rs62065841 := PowerfulCRT.product (m:=266377^3) (n:=233^3) (by decide) (by decide) co62065841 rr266377 rr233
private theorem co64196857 : (266377^3).Coprime (241^3) := by decide +kernel
def rs64196857 : List ℕ := combine (266377^3) (241^3) co64196857 rs266377 rs241
theorem rr64196857 : Covers (64196857^3) rs64196857 := PowerfulCRT.product (m:=266377^3) (n:=241^3) (by decide) (by decide) co64196857 rr266377 rr241
private theorem co68458889 : (266377^3).Coprime (257^3) := by decide +kernel
def rs68458889 : List ℕ := combine (266377^3) (257^3) co68458889 rs266377 rs257
theorem rr68458889 : Covers (68458889^3) rs68458889 := PowerfulCRT.product (m:=266377^3) (n:=257^3) (by decide) (by decide) co68458889 rr266377 rr257
private theorem co74851937 : (266377^3).Coprime (281^3) := by decide +kernel
def rs74851937 : List ℕ := combine (266377^3) (281^3) co74851937 rs266377 rs281
theorem rr74851937 : Covers (74851937^3) rs74851937 := PowerfulCRT.product (m:=266377^3) (n:=281^3) (by decide) (by decide) co74851937 rr266377 rr281
private theorem co83376001 : (266377^3).Coprime (313^3) := by decide +kernel
def rs83376001 : List ℕ := combine (266377^3) (313^3) co83376001 rs266377 rs313
theorem rr83376001 : Covers (83376001^3) rs83376001 := PowerfulCRT.product (m:=266377^3) (n:=313^3) (by decide) (by decide) co83376001 rr266377 rr313
private theorem co290321 : (2993^3).Coprime (97^3) := by decide +kernel
def rs290321 : List ℕ := combine (2993^3) (97^3) co290321 rs2993 rs97
theorem rr290321 : Covers (290321^3) rs290321 := PowerfulCRT.product (m:=2993^3) (n:=97^3) (by decide) (by decide) co290321 rr2993 rr97
private theorem co32806273 : (290321^3).Coprime (113^3) := by decide +kernel
def rs32806273 : List ℕ := combine (290321^3) (113^3) co32806273 rs290321 rs113
theorem rr32806273 : Covers (32806273^3) rs32806273 := PowerfulCRT.product (m:=290321^3) (n:=113^3) (by decide) (by decide) co32806273 rr290321 rr113
private theorem co39773977 : (290321^3).Coprime (137^3) := by decide +kernel
def rs39773977 : List ℕ := combine (290321^3) (137^3) co39773977 rs290321 rs137
theorem rr39773977 : Covers (39773977^3) rs39773977 := PowerfulCRT.product (m:=290321^3) (n:=137^3) (by decide) (by decide) co39773977 rr290321 rr137
private theorem co56031953 : (290321^3).Coprime (193^3) := by decide +kernel
def rs56031953 : List ℕ := combine (290321^3) (193^3) co56031953 rs290321 rs193
theorem rr56031953 : Covers (56031953^3) rs56031953 := PowerfulCRT.product (m:=290321^3) (n:=193^3) (by decide) (by decide) co56031953 rr290321 rr193
private theorem co67644793 : (290321^3).Coprime (233^3) := by decide +kernel
def rs67644793 : List ℕ := combine (290321^3) (233^3) co67644793 rs290321 rs233
theorem rr67644793 : Covers (67644793^3) rs67644793 := PowerfulCRT.product (m:=290321^3) (n:=233^3) (by decide) (by decide) co67644793 rr290321 rr233
private theorem co69967361 : (290321^3).Coprime (241^3) := by decide +kernel
def rs69967361 : List ℕ := combine (290321^3) (241^3) co69967361 rs290321 rs241
theorem rr69967361 : Covers (69967361^3) rs69967361 := PowerfulCRT.product (m:=290321^3) (n:=241^3) (by decide) (by decide) co69967361 rr290321 rr241
private theorem co74612497 : (290321^3).Coprime (257^3) := by decide +kernel
def rs74612497 : List ℕ := combine (290321^3) (257^3) co74612497 rs290321 rs257
theorem rr74612497 : Covers (74612497^3) rs74612497 := PowerfulCRT.product (m:=290321^3) (n:=257^3) (by decide) (by decide) co74612497 rr290321 rr257
private theorem co81580201 : (290321^3).Coprime (281^3) := by decide +kernel
def rs81580201 : List ℕ := combine (290321^3) (281^3) co81580201 rs290321 rs281
theorem rr81580201 : Covers (81580201^3) rs81580201 := PowerfulCRT.product (m:=290321^3) (n:=281^3) (by decide) (by decide) co81580201 rr290321 rr281
private theorem co90870473 : (290321^3).Coprime (313^3) := by decide +kernel
def rs90870473 : List ℕ := combine (290321^3) (313^3) co90870473 rs290321 rs313
theorem rr90870473 : Covers (90870473^3) rs90870473 := PowerfulCRT.product (m:=290321^3) (n:=313^3) (by decide) (by decide) co90870473 rr290321 rr313
private theorem co338209 : (2993^3).Coprime (113^3) := by decide +kernel
def rs338209 : List ℕ := combine (2993^3) (113^3) co338209 rs2993 rs113
theorem rr338209 : Covers (338209^3) rs338209 := PowerfulCRT.product (m:=2993^3) (n:=113^3) (by decide) (by decide) co338209 rr2993 rr113
private theorem co46334633 : (338209^3).Coprime (137^3) := by decide +kernel
def rs46334633 : List ℕ := combine (338209^3) (137^3) co46334633 rs338209 rs137
theorem rr46334633 : Covers (46334633^3) rs46334633 := PowerfulCRT.product (m:=338209^3) (n:=137^3) (by decide) (by decide) co46334633 rr338209 rr137
private theorem co65274337 : (338209^3).Coprime (193^3) := by decide +kernel
def rs65274337 : List ℕ := combine (338209^3) (193^3) co65274337 rs338209 rs193
theorem rr65274337 : Covers (65274337^3) rs65274337 := PowerfulCRT.product (m:=338209^3) (n:=193^3) (by decide) (by decide) co65274337 rr338209 rr193
private theorem co78802697 : (338209^3).Coprime (233^3) := by decide +kernel
def rs78802697 : List ℕ := combine (338209^3) (233^3) co78802697 rs338209 rs233
theorem rr78802697 : Covers (78802697^3) rs78802697 := PowerfulCRT.product (m:=338209^3) (n:=233^3) (by decide) (by decide) co78802697 rr338209 rr233
private theorem co81508369 : (338209^3).Coprime (241^3) := by decide +kernel
def rs81508369 : List ℕ := combine (338209^3) (241^3) co81508369 rs338209 rs241
theorem rr81508369 : Covers (81508369^3) rs81508369 := PowerfulCRT.product (m:=338209^3) (n:=241^3) (by decide) (by decide) co81508369 rr338209 rr241
private theorem co86919713 : (338209^3).Coprime (257^3) := by decide +kernel
def rs86919713 : List ℕ := combine (338209^3) (257^3) co86919713 rs338209 rs257
theorem rr86919713 : Covers (86919713^3) rs86919713 := PowerfulCRT.product (m:=338209^3) (n:=257^3) (by decide) (by decide) co86919713 rr338209 rr257
private theorem co95036729 : (338209^3).Coprime (281^3) := by decide +kernel
def rs95036729 : List ℕ := combine (338209^3) (281^3) co95036729 rs338209 rs281
theorem rr95036729 : Covers (95036729^3) rs95036729 := PowerfulCRT.product (m:=338209^3) (n:=281^3) (by decide) (by decide) co95036729 rr338209 rr281
private theorem co410041 : (2993^3).Coprime (137^3) := by decide +kernel
def rs410041 : List ℕ := combine (2993^3) (137^3) co410041 rs2993 rs137
theorem rr410041 : Covers (410041^3) rs410041 := PowerfulCRT.product (m:=2993^3) (n:=137^3) (by decide) (by decide) co410041 rr2993 rr137
private theorem co79137913 : (410041^3).Coprime (193^3) := by decide +kernel
def rs79137913 : List ℕ := combine (410041^3) (193^3) co79137913 rs410041 rs193
theorem rr79137913 : Covers (79137913^3) rs79137913 := PowerfulCRT.product (m:=410041^3) (n:=193^3) (by decide) (by decide) co79137913 rr410041 rr193
private theorem co95539553 : (410041^3).Coprime (233^3) := by decide +kernel
def rs95539553 : List ℕ := combine (410041^3) (233^3) co95539553 rs410041 rs233
theorem rr95539553 : Covers (95539553^3) rs95539553 := PowerfulCRT.product (m:=410041^3) (n:=233^3) (by decide) (by decide) co95539553 rr410041 rr233
private theorem co98819881 : (410041^3).Coprime (241^3) := by decide +kernel
def rs98819881 : List ℕ := combine (410041^3) (241^3) co98819881 rs410041 rs241
theorem rr98819881 : Covers (98819881^3) rs98819881 := PowerfulCRT.product (m:=410041^3) (n:=241^3) (by decide) (by decide) co98819881 rr410041 rr241
private theorem co105380537 : (410041^3).Coprime (257^3) := by decide +kernel
def rs105380537 : List ℕ := combine (410041^3) (257^3) co105380537 rs410041 rs257
theorem rr105380537 : Covers (105380537^3) rs105380537 := PowerfulCRT.product (m:=410041^3) (n:=257^3) (by decide) (by decide) co105380537 rr410041 rr257
private theorem co3649 : (41^3).Coprime (89^3) := by decide +kernel
def rs3649 : List ℕ := combine (41^3) (89^3) co3649 rs41 rs89
theorem rr3649 : Covers (3649^3) rs3649 := PowerfulCRT.product (m:=41^3) (n:=89^3) (by decide) (by decide) co3649 rr41 rr89
private theorem co353953 : (3649^3).Coprime (97^3) := by decide +kernel
def rs353953 : List ℕ := combine (3649^3) (97^3) co353953 rs3649 rs97
theorem rr353953 : Covers (353953^3) rs353953 := PowerfulCRT.product (m:=3649^3) (n:=97^3) (by decide) (by decide) co353953 rr3649 rr97
private theorem co39996689 : (353953^3).Coprime (113^3) := by decide +kernel
def rs39996689 : List ℕ := combine (353953^3) (113^3) co39996689 rs353953 rs113
theorem rr39996689 : Covers (39996689^3) rs39996689 := PowerfulCRT.product (m:=353953^3) (n:=113^3) (by decide) (by decide) co39996689 rr353953 rr113
private theorem co48491561 : (353953^3).Coprime (137^3) := by decide +kernel
def rs48491561 : List ℕ := combine (353953^3) (137^3) co48491561 rs353953 rs137
theorem rr48491561 : Covers (48491561^3) rs48491561 := PowerfulCRT.product (m:=353953^3) (n:=137^3) (by decide) (by decide) co48491561 rr353953 rr137
private theorem co68312929 : (353953^3).Coprime (193^3) := by decide +kernel
def rs68312929 : List ℕ := combine (353953^3) (193^3) co68312929 rs353953 rs193
theorem rr68312929 : Covers (68312929^3) rs68312929 := PowerfulCRT.product (m:=353953^3) (n:=193^3) (by decide) (by decide) co68312929 rr353953 rr193
private theorem co82471049 : (353953^3).Coprime (233^3) := by decide +kernel
def rs82471049 : List ℕ := combine (353953^3) (233^3) co82471049 rs353953 rs233
theorem rr82471049 : Covers (82471049^3) rs82471049 := PowerfulCRT.product (m:=353953^3) (n:=233^3) (by decide) (by decide) co82471049 rr353953 rr233
private theorem co85302673 : (353953^3).Coprime (241^3) := by decide +kernel
def rs85302673 : List ℕ := combine (353953^3) (241^3) co85302673 rs353953 rs241
theorem rr85302673 : Covers (85302673^3) rs85302673 := PowerfulCRT.product (m:=353953^3) (n:=241^3) (by decide) (by decide) co85302673 rr353953 rr241
private theorem co90965921 : (353953^3).Coprime (257^3) := by decide +kernel
def rs90965921 : List ℕ := combine (353953^3) (257^3) co90965921 rs353953 rs257
theorem rr90965921 : Covers (90965921^3) rs90965921 := PowerfulCRT.product (m:=353953^3) (n:=257^3) (by decide) (by decide) co90965921 rr353953 rr257
private theorem co99460793 : (353953^3).Coprime (281^3) := by decide +kernel
def rs99460793 : List ℕ := combine (353953^3) (281^3) co99460793 rs353953 rs281
theorem rr99460793 : Covers (99460793^3) rs99460793 := PowerfulCRT.product (m:=353953^3) (n:=281^3) (by decide) (by decide) co99460793 rr353953 rr281
private theorem co412337 : (3649^3).Coprime (113^3) := by decide +kernel
def rs412337 : List ℕ := combine (3649^3) (113^3) co412337 rs3649 rs113
theorem rr412337 : Covers (412337^3) rs412337 := PowerfulCRT.product (m:=3649^3) (n:=113^3) (by decide) (by decide) co412337 rr3649 rr113
private theorem co56490169 : (412337^3).Coprime (137^3) := by decide +kernel
def rs56490169 : List ℕ := combine (412337^3) (137^3) co56490169 rs412337 rs137
theorem rr56490169 : Covers (56490169^3) rs56490169 := PowerfulCRT.product (m:=412337^3) (n:=137^3) (by decide) (by decide) co56490169 rr412337 rr137
private theorem co79581041 : (412337^3).Coprime (193^3) := by decide +kernel
def rs79581041 : List ℕ := combine (412337^3) (193^3) co79581041 rs412337 rs193
theorem rr79581041 : Covers (79581041^3) rs79581041 := PowerfulCRT.product (m:=412337^3) (n:=193^3) (by decide) (by decide) co79581041 rr412337 rr193
private theorem co96074521 : (412337^3).Coprime (233^3) := by decide +kernel
def rs96074521 : List ℕ := combine (412337^3) (233^3) co96074521 rs412337 rs233
theorem rr96074521 : Covers (96074521^3) rs96074521 := PowerfulCRT.product (m:=412337^3) (n:=233^3) (by decide) (by decide) co96074521 rr412337 rr233
private theorem co99373217 : (412337^3).Coprime (241^3) := by decide +kernel
def rs99373217 : List ℕ := combine (412337^3) (241^3) co99373217 rs412337 rs241
theorem rr99373217 : Covers (99373217^3) rs99373217 := PowerfulCRT.product (m:=412337^3) (n:=241^3) (by decide) (by decide) co99373217 rr412337 rr241
private theorem co105970609 : (412337^3).Coprime (257^3) := by decide +kernel
def rs105970609 : List ℕ := combine (412337^3) (257^3) co105970609 rs412337 rs257
theorem rr105970609 : Covers (105970609^3) rs105970609 := PowerfulCRT.product (m:=412337^3) (n:=257^3) (by decide) (by decide) co105970609 rr412337 rr257
private theorem co499913 : (3649^3).Coprime (137^3) := by decide +kernel
def rs499913 : List ℕ := combine (3649^3) (137^3) co499913 rs3649 rs137
theorem rr499913 : Covers (499913^3) rs499913 := PowerfulCRT.product (m:=3649^3) (n:=137^3) (by decide) (by decide) co499913 rr3649 rr137
private theorem co96483209 : (499913^3).Coprime (193^3) := by decide +kernel
def rs96483209 : List ℕ := combine (499913^3) (193^3) co96483209 rs499913 rs193
theorem rr96483209 : Covers (96483209^3) rs96483209 := PowerfulCRT.product (m:=499913^3) (n:=193^3) (by decide) (by decide) co96483209 rr499913 rr193
private theorem co116479729 : (499913^3).Coprime (233^3) := by decide +kernel
def rs116479729 : List ℕ := combine (499913^3) (233^3) co116479729 rs499913 rs233
theorem rr116479729 : Covers (116479729^3) rs116479729 := PowerfulCRT.product (m:=499913^3) (n:=233^3) (by decide) (by decide) co116479729 rr499913 rr233
private theorem co120479033 : (499913^3).Coprime (241^3) := by decide +kernel
def rs120479033 : List ℕ := combine (499913^3) (241^3) co120479033 rs499913 rs241
theorem rr120479033 : Covers (120479033^3) rs120479033 := PowerfulCRT.product (m:=499913^3) (n:=241^3) (by decide) (by decide) co120479033 rr499913 rr241
private theorem co3977 : (41^3).Coprime (97^3) := by decide +kernel
def rs3977 : List ℕ := combine (41^3) (97^3) co3977 rs41 rs97
theorem rr3977 : Covers (3977^3) rs3977 := PowerfulCRT.product (m:=41^3) (n:=97^3) (by decide) (by decide) co3977 rr41 rr97
private theorem co449401 : (3977^3).Coprime (113^3) := by decide +kernel
def rs449401 : List ℕ := combine (3977^3) (113^3) co449401 rs3977 rs113
theorem rr449401 : Covers (449401^3) rs449401 := PowerfulCRT.product (m:=3977^3) (n:=113^3) (by decide) (by decide) co449401 rr3977 rr113
private theorem co61567937 : (449401^3).Coprime (137^3) := by decide +kernel
def rs61567937 : List ℕ := combine (449401^3) (137^3) co61567937 rs449401 rs137
theorem rr61567937 : Covers (61567937^3) rs61567937 := PowerfulCRT.product (m:=449401^3) (n:=137^3) (by decide) (by decide) co61567937 rr449401 rr137
private theorem co86734393 : (449401^3).Coprime (193^3) := by decide +kernel
def rs86734393 : List ℕ := combine (449401^3) (193^3) co86734393 rs449401 rs193
theorem rr86734393 : Covers (86734393^3) rs86734393 := PowerfulCRT.product (m:=449401^3) (n:=193^3) (by decide) (by decide) co86734393 rr449401 rr193
private theorem co104710433 : (449401^3).Coprime (233^3) := by decide +kernel
def rs104710433 : List ℕ := combine (449401^3) (233^3) co104710433 rs449401 rs233
theorem rr104710433 : Covers (104710433^3) rs104710433 := PowerfulCRT.product (m:=449401^3) (n:=233^3) (by decide) (by decide) co104710433 rr449401 rr233
private theorem co108305641 : (449401^3).Coprime (241^3) := by decide +kernel
def rs108305641 : List ℕ := combine (449401^3) (241^3) co108305641 rs449401 rs241
theorem rr108305641 : Covers (108305641^3) rs108305641 := PowerfulCRT.product (m:=449401^3) (n:=241^3) (by decide) (by decide) co108305641 rr449401 rr241
private theorem co544849 : (3977^3).Coprime (137^3) := by decide +kernel
def rs544849 : List ℕ := combine (3977^3) (137^3) co544849 rs3977 rs137
theorem rr544849 : Covers (544849^3) rs544849 := PowerfulCRT.product (m:=3977^3) (n:=137^3) (by decide) (by decide) co544849 rr3977 rr137
private theorem co105155857 : (544849^3).Coprime (193^3) := by decide +kernel
def rs105155857 : List ℕ := combine (544849^3) (193^3) co105155857 rs544849 rs193
theorem rr105155857 : Covers (105155857^3) rs105155857 := PowerfulCRT.product (m:=544849^3) (n:=193^3) (by decide) (by decide) co105155857 rr544849 rr193
private theorem co4633 : (41^3).Coprime (113^3) := by decide +kernel
def rs4633 : List ℕ := combine (41^3) (113^3) co4633 rs41 rs113
theorem rr4633 : Covers (4633^3) rs4633 := PowerfulCRT.product (m:=41^3) (n:=113^3) (by decide) (by decide) co4633 rr41 rr113
private theorem co634721 : (4633^3).Coprime (137^3) := by decide +kernel
def rs634721 : List ℕ := combine (4633^3) (137^3) co634721 rs4633 rs137
theorem rr634721 : Covers (634721^3) rs634721 := PowerfulCRT.product (m:=4633^3) (n:=137^3) (by decide) (by decide) co634721 rr4633 rr137
private theorem co122501153 : (634721^3).Coprime (193^3) := by decide +kernel
def rs122501153 : List ℕ := combine (634721^3) (193^3) co122501153 rs634721 rs193
theorem rr122501153 : Covers (122501153^3) rs122501153 := PowerfulCRT.product (m:=634721^3) (n:=193^3) (by decide) (by decide) co122501153 rr634721 rr193
private theorem co6497 : (73^3).Coprime (89^3) := by decide +kernel
def rs6497 : List ℕ := combine (73^3) (89^3) co6497 rs73 rs89
theorem rr6497 : Covers (6497^3) rs6497 := PowerfulCRT.product (m:=73^3) (n:=89^3) (by decide) (by decide) co6497 rr73 rr89
private theorem co630209 : (6497^3).Coprime (97^3) := by decide +kernel
def rs630209 : List ℕ := combine (6497^3) (97^3) co630209 rs6497 rs97
theorem rr630209 : Covers (630209^3) rs630209 := PowerfulCRT.product (m:=6497^3) (n:=97^3) (by decide) (by decide) co630209 rr6497 rr97
private theorem co71213617 : (630209^3).Coprime (113^3) := by decide +kernel
def rs71213617 : List ℕ := combine (630209^3) (113^3) co71213617 rs630209 rs113
theorem rr71213617 : Covers (71213617^3) rs71213617 := PowerfulCRT.product (m:=630209^3) (n:=113^3) (by decide) (by decide) co71213617 rr630209 rr113
private theorem co86338633 : (630209^3).Coprime (137^3) := by decide +kernel
def rs86338633 : List ℕ := combine (630209^3) (137^3) co86338633 rs630209 rs137
theorem rr86338633 : Covers (86338633^3) rs86338633 := PowerfulCRT.product (m:=630209^3) (n:=137^3) (by decide) (by decide) co86338633 rr630209 rr137
private theorem co121630337 : (630209^3).Coprime (193^3) := by decide +kernel
def rs121630337 : List ℕ := combine (630209^3) (193^3) co121630337 rs630209 rs193
theorem rr121630337 : Covers (121630337^3) rs121630337 := PowerfulCRT.product (m:=630209^3) (n:=193^3) (by decide) (by decide) co121630337 rr630209 rr193
private theorem co734161 : (6497^3).Coprime (113^3) := by decide +kernel
def rs734161 : List ℕ := combine (6497^3) (113^3) co734161 rs6497 rs113
theorem rr734161 : Covers (734161^3) rs734161 := PowerfulCRT.product (m:=6497^3) (n:=113^3) (by decide) (by decide) co734161 rr6497 rr113
private theorem co100580057 : (734161^3).Coprime (137^3) := by decide +kernel
def rs100580057 : List ℕ := combine (734161^3) (137^3) co100580057 rs734161 rs137
theorem rr100580057 : Covers (100580057^3) rs100580057 := PowerfulCRT.product (m:=734161^3) (n:=137^3) (by decide) (by decide) co100580057 rr734161 rr137
private theorem co141693073 : (734161^3).Coprime (193^3) := by decide +kernel
def rs141693073 : List ℕ := combine (734161^3) (193^3) co141693073 rs734161 rs193
theorem rr141693073 : Covers (141693073^3) rs141693073 := PowerfulCRT.product (m:=734161^3) (n:=193^3) (by decide) (by decide) co141693073 rr734161 rr193
private theorem co7081 : (73^3).Coprime (97^3) := by decide +kernel
def rs7081 : List ℕ := combine (73^3) (97^3) co7081 rs73 rs97
theorem rr7081 : Covers (7081^3) rs7081 := PowerfulCRT.product (m:=73^3) (n:=97^3) (by decide) (by decide) co7081 rr73 rr97
private theorem co800153 : (7081^3).Coprime (113^3) := by decide +kernel
def rs800153 : List ℕ := combine (7081^3) (113^3) co800153 rs7081 rs113
theorem rr800153 : Covers (800153^3) rs800153 := PowerfulCRT.product (m:=7081^3) (n:=113^3) (by decide) (by decide) co800153 rr7081 rr113
private theorem co109620961 : (800153^3).Coprime (137^3) := by decide +kernel
def rs109620961 : List ℕ := combine (800153^3) (137^3) co109620961 rs800153 rs137
theorem rr109620961 : Covers (109620961^3) rs109620961 := PowerfulCRT.product (m:=800153^3) (n:=137^3) (by decide) (by decide) co109620961 rr800153 rr137
private theorem co8633 : (89^3).Coprime (97^3) := by decide +kernel
def rs8633 : List ℕ := combine (89^3) (97^3) co8633 rs89 rs97
theorem rr8633 : Covers (8633^3) rs8633 := PowerfulCRT.product (m:=89^3) (n:=97^3) (by decide) (by decide) co8633 rr89 rr97
private theorem co975529 : (8633^3).Coprime (113^3) := by decide +kernel
def rs975529 : List ℕ := combine (8633^3) (113^3) co975529 rs8633 rs113
theorem rr975529 : Covers (975529^3) rs975529 := PowerfulCRT.product (m:=8633^3) (n:=113^3) (by decide) (by decide) co975529 rr8633 rr113
private theorem co133647473 : (975529^3).Coprime (137^3) := by decide +kernel
def rs133647473 : List ℕ := combine (975529^3) (137^3) co133647473 rs975529 rs137
theorem rr133647473 : Covers (133647473^3) rs133647473 := PowerfulCRT.product (m:=975529^3) (n:=137^3) (by decide) (by decide) co133647473 rr975529 rr137
end PowerfulEuclid.Divisors
