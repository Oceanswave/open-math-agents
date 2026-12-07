import LockSeedTo49
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def initialCell54 : Box:=⟨0x2fdb24d1,0x71d78dba,0x70dc7aba,0x10c7aafb3,0x1ae761627dceec,0x40000000000000⟩
private def step54 : Word:=⟨0x41fc68e9,0x2fdb24d1,0x9b9e34f9,0x70dc7aba,0x1ae761627dceec,0x40000000000000⟩
private theorem reach54 : Reach initialCell54 := (show (step54.act root)=initialCell54 by decide +kernel) ▸ (computed (depth:=12) (n:=54) (k:=0x1ae761627dceec) (w:=step54) (by decide +kernel)) root root_reach
theorem locked54 : Locked initialCell54:=lock locked49 reach54 (by unfold Nested;decide +kernel)
def initialCell62 : Box:=⟨0x9b95271af,0x1721b52098,0x212020372,0x4ecce4601,0x1ae761627dceec6f,0x4000000000000000⟩
private def step62 : Word:=⟨0xd6862aee9,0x9b95271af,0x2dacc428f,0x212020372,0x1ae761627dceec6f,0x4000000000000000⟩
private theorem reach62 : Reach initialCell62 := (show (step62.act root)=initialCell62 by decide +kernel) ▸ (computed (depth:=12) (n:=62) (k:=0x1ae761627dceec6f) (w:=step62) (by decide +kernel)) root root_reach
theorem locked62 : Locked initialCell62:=lock locked54 reach62 (by unfold Nested;decide +kernel)
def initialCell70 : Box:=⟨0xb67f4147ba,0x1b221cb978d,0x7d989d0187,0x12ac608dc91,0x1ae761627dceec6f79,0x400000000000000000⟩
private def step70 : Word:=⟨0xfba28a4fd3,0xb67f4147ba,0xad2d6bdb0a,0x7d989d0187,0x1ae761627dceec6f79,0x400000000000000000⟩
private theorem reach70 : Reach initialCell70 := (show (step70.act root)=initialCell70 by decide +kernel) ▸ (computed (depth:=12) (n:=70) (k:=0x1ae761627dceec6f79) (w:=step70) (by decide +kernel)) root root_reach
theorem locked70 : Locked initialCell70:=lock locked62 reach70 (by unfold Nested;decide +kernel)
def initialCell80 : Box:=⟨0x2721e4618598,0x5d16ff534e1b,0x43b3a3eb333b,0xa10d4274a8bd,0x6b9d8589f73bb1bde592,0x100000000000000000000⟩
private def step80 : Word:=⟨0x35f51af1c883,0x2721e4618598,0x5d599e897582,0x43b3a3eb333b,0x6b9d8589f73bb1bde592,0x100000000000000000000⟩
private theorem reach80 : Reach initialCell80 := (show (step80.act root)=initialCell80 by decide +kernel) ▸ (computed (depth:=12) (n:=80) (k:=0x6b9d8589f73bb1bde592) (w:=step80) (by decide +kernel)) root root_reach
theorem locked80 : Locked initialCell80:=lock locked70 reach80 (by unfold Nested;decide +kernel)
def initialCell92 : Box:=⟨0x20a68297ec23b1,0x4dab965c9a10a9,0x140f7b043ca549,0x2fb881203bbc30,0x6b9d8589f73bb1bde592835,0x100000000000000000000000⟩
private def step92 : Word:=⟨0x2d0513c4adecf8,0x20a68297ec23b1,0x1ba9061bff16e7,0x140f7b043ca549,0x6b9d8589f73bb1bde592835,0x100000000000000000000000⟩
private theorem reach92 : Reach initialCell92 := (show (step92.act root)=initialCell92 by decide +kernel) ▸ (computed (depth:=12) (n:=92) (k:=0x6b9d8589f73bb1bde592835) (w:=step92) (by decide +kernel)) root root_reach
theorem locked92 : Locked initialCell92:=lock locked80 reach92 (by unfold Nested;decide +kernel)
def initialCell107 : Box:=⟨0x5c2db87260b0feda,0xdb47489aa7f882d7,0x33bda442a1028e1b,0x7b154eec6fcf50ee,0x35cec2c4fb9dd8def2c941ad25d,0x800000000000000000000000000⟩
private def step107 : Word:=⟨0x7f199028474783fd,0x5c2db87260b0feda,0x4757aaa9ceccc2d3,0x33bda442a1028e1b,0x35cec2c4fb9dd8def2c941ad25d,0x800000000000000000000000000⟩
private theorem reach107 : Reach initialCell107 := (show (step107.act root)=initialCell107 by decide +kernel) ▸ (computed (depth:=12) (n:=107) (k:=0x35cec2c4fb9dd8def2c941ad25d) (w:=step107) (by decide +kernel)) root root_reach
theorem locked107 : Locked initialCell107:=lock locked92 reach107 (by unfold Nested;decide +kernel)
def initialCell126 : Box:=⟨0x146d069a46c5844dfb6,0x309708af5d35ef52de5,0x374d2601099ecbd0a57,0x838da3ece8d49a6950b,0x1ae761627dceec6f7964a0d692ecfa64,0x40000000000000000000000000000000⟩
private def step126 : Word:=⟨0x1c2a021516706b04e2f,0x146d069a46c5844dfb6,0x4c407debdf35ce98ab4,0x374d2601099ecbd0a57,0x1ae761627dceec6f7964a0d692ecfa64,0x40000000000000000000000000000000⟩
private theorem reach126 : Reach initialCell126 := (show (step126.act root)=initialCell126 by decide +kernel) ▸ (computed (depth:=12) (n:=126) (k:=0x1ae761627dceec6f7964a0d692ecfa64) (w:=step126) (by decide +kernel)) root root_reach
theorem locked126 : Locked initialCell126:=lock locked107 reach126 (by unfold Nested;decide +kernel)
def initialCell148 : Box:=⟨0x36ca3a4a8dbf9caf0a46b2,0x8256334a57571fb0802235,0x454230b8cea343d6c89a53,0xa4c1590257075afd6a516f,0x6b9d8589f73bb1bde592835a4bb3e991b86ee,0x10000000000000000000000000000000000000⟩
private def step148 : Word:=⟨0x4b8bf8ffc997830175db83,0x36ca3a4a8dbf9caf0a46b2,0x5f7f284988641726a1b71c,0x454230b8cea343d6c89a53,0x6b9d8589f73bb1bde592835a4bb3e991b86ee,0x10000000000000000000000000000000000000⟩
private theorem reach148 : Reach initialCell148 := (show (step148.act root)=initialCell148 by decide +kernel) ▸ (computed (depth:=12) (n:=148) (k:=0x6b9d8589f73bb1bde592835a4bb3e991b86ee) (w:=step148) (by decide +kernel)) root root_reach
theorem locked148 : Locked initialCell148:=lock locked126 reach148 (by unfold Nested;decide +kernel)
def initialCell174 : Box:=⟨0x209f7007f57ef7b939b893353d,0x4d9ac35138169039a1d5a393fc,0x33126e77610599ada57e30c4f2,0x797e06b432d8038e08e84a4e83,0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3a,0x40000000000000000000000000000000000000000000⟩
private def step174 : Word:=⟨0x2cfb534942979880681d105ebf,0x209f7007f57ef7b939b893353d,0x466b983cd1d269e0636a198991,0x33126e77610599ada57e30c4f2,0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3a,0x40000000000000000000000000000000000000000000⟩
private theorem reach174 : Reach initialCell174 := (show (step174.act root)=initialCell174 by decide +kernel) ▸ (computed (depth:=12) (n:=174) (k:=0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3a) (w:=step174) (by decide +kernel)) root root_reach
theorem locked174 : Locked initialCell174:=lock locked148 reach174 (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
