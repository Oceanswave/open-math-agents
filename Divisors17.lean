import SieveFour
namespace PowerfulEuclid.MoreDivisors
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
def rs617 : List ℕ := [9929816, 224955297, 42299808, 192585305]
theorem rr617 : Covers (617^3) rs617 := by
  have h := PowerfulCRT.primeCube (p:=617) (by norm_num) (by decide) (9929816 : ZMod (617^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (9929816 : ZMod (617^3))=rs617 by decide +kernel) ▸ h
def rs761 : List ℕ := [68906329, 371804752, 111519358, 329191723]
theorem rr761 : Covers (761^3) rs761 := by
  have h := PowerfulCRT.primeCube (p:=761) (by norm_num) (by decide) (68906329 : ZMod (761^3)) (by decide +kernel)
  exact (show PowerfulCRT.signs (68906329 : ZMod (761^3))=rs761 by decide +kernel) ▸ h
private theorem co697 : (17^3).Coprime (41^3) := by decide +kernel
def rs697 : List ℕ := combine (17^3) (41^3) co697 rs17 rs41
theorem rr697 : Covers (697^3) rs697 := PowerfulCRT.product (m:=17^3) (n:=41^3) (by decide) (by decide) co697 rr17 rr41
private theorem co50881 : (697^3).Coprime (73^3) := by decide +kernel
def rs50881 : List ℕ := combine (697^3) (73^3) co50881 rs697 rs73
theorem rr50881 : Covers (50881^3) rs50881 := PowerfulCRT.product (m:=697^3) (n:=73^3) (by decide) (by decide) co50881 rr697 rr73
private theorem co38720441 : (50881^3).Coprime (761^3) := by decide +kernel
def rs38720441 : List ℕ := combine (50881^3) (761^3) co38720441 rs50881 rs761
theorem rr38720441 : Covers (38720441^3) rs38720441 := PowerfulCRT.product (m:=50881^3) (n:=761^3) (by decide) (by decide) co38720441 rr50881 rr761
theorem no38720441 : ExcludesDivisor 38720441 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38720441 ?_
  · simp
  · decide +kernel
private theorem co78761 : (697^3).Coprime (113^3) := by decide +kernel
def rs78761 : List ℕ := combine (697^3) (113^3) co78761 rs697 rs113
theorem rr78761 : Covers (78761^3) rs78761 := PowerfulCRT.product (m:=697^3) (n:=113^3) (by decide) (by decide) co78761 rr697 rr113
private theorem co48595537 : (78761^3).Coprime (617^3) := by decide +kernel
def rs48595537 : List ℕ := combine (78761^3) (617^3) co48595537 rs78761 rs617
theorem rr48595537 : Covers (48595537^3) rs48595537 := PowerfulCRT.product (m:=78761^3) (n:=617^3) (by decide) (by decide) co48595537 rr78761 rr617
theorem no48595537 : ExcludesDivisor 48595537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48595537 ?_
  · simp
  · decide +kernel
private theorem co179129 : (697^3).Coprime (257^3) := by decide +kernel
def rs179129 : List ℕ := combine (697^3) (257^3) co179129 rs697 rs257
theorem rr179129 : Covers (179129^3) rs179129 := PowerfulCRT.product (m:=697^3) (n:=257^3) (by decide) (by decide) co179129 rr697 rr257
private theorem co73263761 : (179129^3).Coprime (409^3) := by decide +kernel
def rs73263761 : List ℕ := combine (179129^3) (409^3) co73263761 rs179129 rs409
theorem rr73263761 : Covers (73263761^3) rs73263761 := PowerfulCRT.product (m:=179129^3) (n:=409^3) (by decide) (by decide) co73263761 rr179129 rr409
theorem no73263761 : ExcludesDivisor 73263761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73263761 ?_
  · simp
  · decide +kernel
private theorem co234889 : (697^3).Coprime (337^3) := by decide +kernel
def rs234889 : List ℕ := combine (697^3) (337^3) co234889 rs697 rs337
theorem rr234889 : Covers (234889^3) rs234889 := PowerfulCRT.product (m:=697^3) (n:=337^3) (by decide) (by decide) co234889 rr697 rr337
private theorem co82915817 : (234889^3).Coprime (353^3) := by decide +kernel
def rs82915817 : List ℕ := combine (234889^3) (353^3) co82915817 rs234889 rs353
theorem rr82915817 : Covers (82915817^3) rs82915817 := PowerfulCRT.product (m:=234889^3) (n:=353^3) (by decide) (by decide) co82915817 rr234889 rr353
theorem no82915817 : ExcludesDivisor 82915817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82915817 ?_
  · simp
  · decide +kernel
private theorem co1241 : (17^3).Coprime (73^3) := by decide +kernel
def rs1241 : List ℕ := combine (17^3) (73^3) co1241 rs17 rs73
theorem rr1241 : Covers (1241^3) rs1241 := PowerfulCRT.product (m:=17^3) (n:=73^3) (by decide) (by decide) co1241 rr17 rr73
private theorem co110449 : (1241^3).Coprime (89^3) := by decide +kernel
def rs110449 : List ℕ := combine (1241^3) (89^3) co110449 rs1241 rs89
theorem rr110449 : Covers (110449^3) rs110449 := PowerfulCRT.product (m:=1241^3) (n:=89^3) (by decide) (by decide) co110449 rr1241 rr89
private theorem co57543929 : (110449^3).Coprime (521^3) := by decide +kernel
def rs57543929 : List ℕ := combine (110449^3) (521^3) co57543929 rs110449 rs521
theorem rr57543929 : Covers (57543929^3) rs57543929 := PowerfulCRT.product (m:=110449^3) (n:=521^3) (by decide) (by decide) co57543929 rr110449 rr521
theorem no57543929 : ExcludesDivisor 57543929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57543929 ?_
  · simp
  · decide +kernel
private theorem co140233 : (1241^3).Coprime (113^3) := by decide +kernel
def rs140233 : List ℕ := combine (1241^3) (113^3) co140233 rs1241 rs113
theorem rr140233 : Covers (140233^3) rs140233 := PowerfulCRT.product (m:=1241^3) (n:=113^3) (by decide) (by decide) co140233 rr1241 rr113
private theorem co64086481 : (140233^3).Coprime (457^3) := by decide +kernel
def rs64086481 : List ℕ := combine (140233^3) (457^3) co64086481 rs140233 rs457
theorem rr64086481 : Covers (64086481^3) rs64086481 := PowerfulCRT.product (m:=140233^3) (n:=457^3) (by decide) (by decide) co64086481 rr140233 rr457
theorem no64086481 : ExcludesDivisor 64086481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr64086481 ?_
  · simp
  · decide +kernel
private theorem co239513 : (1241^3).Coprime (193^3) := by decide +kernel
def rs239513 : List ℕ := combine (1241^3) (193^3) co239513 rs1241 rs193
theorem rr239513 : Covers (239513^3) rs239513 := PowerfulCRT.product (m:=1241^3) (n:=193^3) (by decide) (by decide) co239513 rr1241 rr193
private theorem co84548089 : (239513^3).Coprime (353^3) := by decide +kernel
def rs84548089 : List ℕ := combine (239513^3) (353^3) co84548089 rs239513 rs353
theorem rr84548089 : Covers (84548089^3) rs84548089 := PowerfulCRT.product (m:=239513^3) (n:=353^3) (by decide) (by decide) co84548089 rr239513 rr353
theorem no84548089 : ExcludesDivisor 84548089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr84548089 ?_
  · simp
  · decide +kernel
private theorem co299081 : (1241^3).Coprime (241^3) := by decide +kernel
def rs299081 : List ℕ := combine (1241^3) (241^3) co299081 rs1241 rs241
theorem rr299081 : Covers (299081^3) rs299081 := PowerfulCRT.product (m:=1241^3) (n:=241^3) (by decide) (by decide) co299081 rr1241 rr241
private theorem co93612353 : (299081^3).Coprime (313^3) := by decide +kernel
def rs93612353 : List ℕ := combine (299081^3) (313^3) co93612353 rs299081 rs313
theorem rr93612353 : Covers (93612353^3) rs93612353 := PowerfulCRT.product (m:=299081^3) (n:=313^3) (by decide) (by decide) co93612353 rr299081 rr313
theorem no93612353 : ExcludesDivisor 93612353 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr93612353 ?_
  · simp
  · decide +kernel
private theorem co1513 : (17^3).Coprime (89^3) := by decide +kernel
def rs1513 : List ℕ := combine (17^3) (89^3) co1513 rs17 rs89
theorem rr1513 : Covers (1513^3) rs1513 := PowerfulCRT.product (m:=17^3) (n:=89^3) (by decide) (by decide) co1513 rr17 rr89
private theorem co146761 : (1513^3).Coprime (97^3) := by decide +kernel
def rs146761 : List ℕ := combine (1513^3) (97^3) co146761 rs1513 rs97
theorem rr146761 : Covers (146761^3) rs146761 := PowerfulCRT.product (m:=1513^3) (n:=97^3) (by decide) (by decide) co146761 rr1513 rr97
private theorem co65895689 : (146761^3).Coprime (449^3) := by decide +kernel
def rs65895689 : List ℕ := combine (146761^3) (449^3) co65895689 rs146761 rs449
theorem rr65895689 : Covers (65895689^3) rs65895689 := PowerfulCRT.product (m:=146761^3) (n:=449^3) (by decide) (by decide) co65895689 rr146761 rr449
theorem no65895689 : ExcludesDivisor 65895689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65895689 ?_
  · simp
  · decide +kernel
private theorem co1649 : (17^3).Coprime (97^3) := by decide +kernel
def rs1649 : List ℕ := combine (17^3) (97^3) co1649 rs17 rs97
theorem rr1649 : Covers (1649^3) rs1649 := PowerfulCRT.product (m:=17^3) (n:=97^3) (by decide) (by decide) co1649 rr17 rr97
private theorem co186337 : (1649^3).Coprime (113^3) := by decide +kernel
def rs186337 : List ℕ := combine (1649^3) (113^3) co186337 rs1649 rs113
theorem rr186337 : Covers (186337^3) rs186337 := PowerfulCRT.product (m:=1649^3) (n:=113^3) (by decide) (by decide) co186337 rr1649 rr113
private theorem co74721137 : (186337^3).Coprime (401^3) := by decide +kernel
def rs74721137 : List ℕ := combine (186337^3) (401^3) co74721137 rs186337 rs401
theorem rr74721137 : Covers (74721137^3) rs74721137 := PowerfulCRT.product (m:=186337^3) (n:=401^3) (by decide) (by decide) co74721137 rr186337 rr401
theorem no74721137 : ExcludesDivisor 74721137 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74721137 ?_
  · simp
  · decide +kernel
private theorem co1921 : (17^3).Coprime (113^3) := by decide +kernel
def rs1921 : List ℕ := combine (17^3) (113^3) co1921 rs17 rs113
theorem rr1921 : Covers (1921^3) rs1921 := PowerfulCRT.product (m:=17^3) (n:=113^3) (by decide) (by decide) co1921 rr17 rr113
private theorem co263177 : (1921^3).Coprime (137^3) := by decide +kernel
def rs263177 : List ℕ := combine (1921^3) (137^3) co263177 rs1921 rs137
theorem rr263177 : Covers (263177^3) rs263177 := PowerfulCRT.product (m:=1921^3) (n:=137^3) (by decide) (by decide) co263177 rr1921 rr137
private theorem co88690649 : (263177^3).Coprime (337^3) := by decide +kernel
def rs88690649 : List ℕ := combine (263177^3) (337^3) co88690649 rs263177 rs337
theorem rr88690649 : Covers (88690649^3) rs88690649 := PowerfulCRT.product (m:=263177^3) (n:=337^3) (by decide) (by decide) co88690649 rr263177 rr337
theorem no88690649 : ExcludesDivisor 88690649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr88690649 ?_
  · simp
  · decide +kernel
private theorem co370753 : (1921^3).Coprime (193^3) := by decide +kernel
def rs370753 : List ℕ := combine (1921^3) (193^3) co370753 rs1921 rs193
theorem rr370753 : Covers (370753^3) rs370753 := PowerfulCRT.product (m:=1921^3) (n:=193^3) (by decide) (by decide) co370753 rr1921 rr193
private theorem co104181593 : (370753^3).Coprime (281^3) := by decide +kernel
def rs104181593 : List ℕ := combine (370753^3) (281^3) co104181593 rs370753 rs281
theorem rr104181593 : Covers (104181593^3) rs104181593 := PowerfulCRT.product (m:=370753^3) (n:=281^3) (by decide) (by decide) co104181593 rr370753 rr281
theorem no104181593 : ExcludesDivisor 104181593 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr104181593 ?_
  · simp
  · decide +kernel
private theorem co447593 : (1921^3).Coprime (233^3) := by decide +kernel
def rs447593 : List ℕ := combine (1921^3) (233^3) co447593 rs1921 rs233
theorem rr447593 : Covers (447593^3) rs447593 := PowerfulCRT.product (m:=1921^3) (n:=233^3) (by decide) (by decide) co447593 rr1921 rr233
private theorem co115031401 : (447593^3).Coprime (257^3) := by decide +kernel
def rs115031401 : List ℕ := combine (447593^3) (257^3) co115031401 rs447593 rs257
theorem rr115031401 : Covers (115031401^3) rs115031401 := PowerfulCRT.product (m:=447593^3) (n:=257^3) (by decide) (by decide) co115031401 rr447593 rr257
theorem no115031401 : ExcludesDivisor 115031401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr115031401 ?_
  · simp
  · decide +kernel
private theorem co2329 : (17^3).Coprime (137^3) := by decide +kernel
def rs2329 : List ℕ := combine (17^3) (137^3) co2329 rs17 rs137
theorem rr2329 : Covers (2329^3) rs2329 := PowerfulCRT.product (m:=17^3) (n:=137^3) (by decide) (by decide) co2329 rr17 rr137
private theorem co449497 : (2329^3).Coprime (193^3) := by decide +kernel
def rs449497 : List ℕ := combine (2329^3) (193^3) co449497 rs2329 rs193
theorem rr449497 : Covers (449497^3) rs449497 := PowerfulCRT.product (m:=2329^3) (n:=193^3) (by decide) (by decide) co449497 rr2329 rr193
private theorem co115520729 : (449497^3).Coprime (257^3) := by decide +kernel
def rs115520729 : List ℕ := combine (449497^3) (257^3) co115520729 rs449497 rs257
theorem rr115520729 : Covers (115520729^3) rs115520729 := PowerfulCRT.product (m:=449497^3) (n:=257^3) (by decide) (by decide) co115520729 rr449497 rr257
theorem no115520729 : ExcludesDivisor 115520729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr115520729 ?_
  · simp
  · decide +kernel
private theorem co3977 : (41^3).Coprime (97^3) := by decide +kernel
def rs3977 : List ℕ := combine (41^3) (97^3) co3977 rs41 rs97
theorem rr3977 : Covers (3977^3) rs3977 := PowerfulCRT.product (m:=41^3) (n:=97^3) (by decide) (by decide) co3977 rr41 rr97
private theorem co449401 : (3977^3).Coprime (113^3) := by decide +kernel
def rs449401 : List ℕ := combine (3977^3) (113^3) co449401 rs3977 rs113
theorem rr449401 : Covers (449401^3) rs449401 := PowerfulCRT.product (m:=3977^3) (n:=113^3) (by decide) (by decide) co449401 rr3977 rr113
private theorem co115496057 : (449401^3).Coprime (257^3) := by decide +kernel
def rs115496057 : List ℕ := combine (449401^3) (257^3) co115496057 rs449401 rs257
theorem rr115496057 : Covers (115496057^3) rs115496057 := PowerfulCRT.product (m:=449401^3) (n:=257^3) (by decide) (by decide) co115496057 rr449401 rr257
theorem no115496057 : ExcludesDivisor 115496057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr115496057 ?_
  · simp
  · decide +kernel
private theorem co544849 : (3977^3).Coprime (137^3) := by decide +kernel
def rs544849 : List ℕ := combine (3977^3) (137^3) co544849 rs3977 rs137
theorem rr544849 : Covers (544849^3) rs544849 := PowerfulCRT.product (m:=3977^3) (n:=137^3) (by decide) (by decide) co544849 rr3977 rr137
private theorem co126949817 : (544849^3).Coprime (233^3) := by decide +kernel
def rs126949817 : List ℕ := combine (544849^3) (233^3) co126949817 rs544849 rs233
theorem rr126949817 : Covers (126949817^3) rs126949817 := PowerfulCRT.product (m:=544849^3) (n:=233^3) (by decide) (by decide) co126949817 rr544849 rr233
theorem no126949817 : ExcludesDivisor 126949817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr126949817 ?_
  · simp
  · decide +kernel
private theorem co7081 : (73^3).Coprime (97^3) := by decide +kernel
def rs7081 : List ℕ := combine (73^3) (97^3) co7081 rs73 rs97
theorem rr7081 : Covers (7081^3) rs7081 := PowerfulCRT.product (m:=73^3) (n:=97^3) (by decide) (by decide) co7081 rr73 rr97
private theorem co800153 : (7081^3).Coprime (113^3) := by decide +kernel
def rs800153 : List ℕ := combine (7081^3) (113^3) co800153 rs7081 rs113
theorem rr800153 : Covers (800153^3) rs800153 := PowerfulCRT.product (m:=7081^3) (n:=113^3) (by decide) (by decide) co800153 rr7081 rr113
private theorem co154429529 : (800153^3).Coprime (193^3) := by decide +kernel
def rs154429529 : List ℕ := combine (800153^3) (193^3) co154429529 rs800153 rs193
theorem rr154429529 : Covers (154429529^3) rs154429529 := PowerfulCRT.product (m:=800153^3) (n:=193^3) (by decide) (by decide) co154429529 rr800153 rr193
theorem no154429529 : ExcludesDivisor 154429529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr154429529 ?_
  · simp
  · decide +kernel
def extra : List ℕ := [38720441, 48595537, 73263761, 82915817, 57543929, 64086481, 84548089, 93612353, 65895689, 74721137, 88690649, 104181593, 115031401, 115520729, 115496057, 126949817, 154429529]
theorem allExtra : ∀ d∈extra, ExcludesDivisor d := by
  intro d h
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no38720441
  · exact h ▸ no48595537
  · exact h ▸ no73263761
  · exact h ▸ no82915817
  · exact h ▸ no57543929
  · exact h ▸ no64086481
  · exact h ▸ no84548089
  · exact h ▸ no93612353
  · exact h ▸ no65895689
  · exact h ▸ no74721137
  · exact h ▸ no88690649
  · exact h ▸ no104181593
  · exact h ▸ no115031401
  · exact h ▸ no115520729
  · exact h ▸ no115496057
  · exact h ▸ no126949817
  · exact h ▸ no154429529
end PowerfulEuclid.MoreDivisors
