import SeedLive18
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def initialCell22 : Box:=⟨0x1106,0x287f,0xdd9,0x20f1,0x1ae761,0x400000⟩
private def step22 : Word:=⟨0x1779,0x1106,0x1318,0xdd9,0x1ae761,0x400000⟩
private theorem reach22 : Reach initialCell22 := (show (step22.act root)=initialCell22 by decide +kernel) ▸ (computed (depth:=12) (n:=22) (k:=0x1ae761) (w:=step22) (by decide +kernel)) root root_reach
theorem locked22 : Locked initialCell22:=lock locked18 reach22 (by unfold Nested;decide +kernel)
def initialCell24 : Box:=⟨0x2fe5,0x71ef,0x1edf,0x4970,0x6b9d85,0x1000000⟩
private def step24 : Word:=⟨0x420a,0x2fe5,0x2a91,0x1edf,0x6b9d85,0x1000000⟩
private theorem reach24 : Reach initialCell24 := (show (step24.act root)=initialCell24 by decide +kernel) ▸ (computed (depth:=12) (n:=24) (k:=0x6b9d85) (w:=step24) (by decide +kernel)) root root_reach
theorem locked24 : Locked initialCell24:=lock locked22 reach24 (by unfold Nested;decide +kernel)
def initialCell28 : Box:=⟨0x4ec4,0xbb5f,0x10b2b,0x27b8d,0x6b9d858,0x10000000⟩
private def step28 : Word:=⟨0x6c9b,0x4ec4,0x17062,0x10b2b,0x6b9d858,0x10000000⟩
private theorem reach28 : Reach initialCell28 := (show (step28.act root)=initialCell28 by decide +kernel) ▸ (computed (depth:=12) (n:=28) (k:=0x6b9d858) (w:=step28) (by decide +kernel)) root root_reach
theorem locked28 : Locked initialCell28:=lock locked24 reach28 (by unfold Nested;decide +kernel)
def initialCell30 : Box:=⟨0x159ef,0x336ec,0x2651a,0x5b279,0x1ae76162,0x40000000⟩
private def step30 : Word:=⟨0x1dcfd,0x159ef,0x34d5f,0x2651a,0x1ae76162,0x40000000⟩
private theorem reach30 : Reach initialCell30 := (show (step30.act root)=initialCell30 by decide +kernel) ▸ (computed (depth:=12) (n:=30) (k:=0x1ae76162) (w:=step30) (by decide +kernel)) root root_reach
theorem locked30 : Locked initialCell30:=lock locked28 reach30 (by unfold Nested;decide +kernel)
def initialCell35 : Box:=⟨0x105613,0x26dc80,0x3bf09,0x8e965,0x35cec2c4f,0x800000000⟩
private def step35 : Word:=⟨0x16866d,0x105613,0x52a5c,0x3bf09,0x35cec2c4f,0x800000000⟩
private theorem reach35 : Reach initialCell35 := (show (step35.act root)=initialCell35 by decide +kernel) ▸ (computed (depth:=12) (n:=35) (k:=0x35cec2c4f) (w:=step35) (by decide +kernel)) root root_reach
theorem locked35 : Locked initialCell35:=lock locked30 reach35 (by unfold Nested;decide +kernel)
def initialCell40 : Box:=⟨0x5b918b,0xd9d3c3,0x17d425,0x38af4a,0x6b9d8589f7,0x10000000000⟩
private def step40 : Word:=⟨0x7e4238,0x5b918b,0x20db25,0x17d425,0x6b9d8589f7,0x10000000000⟩
private theorem reach40 : Reach initialCell40 := (show (step40.act root)=initialCell40 by decide +kernel) ▸ (computed (depth:=12) (n:=40) (k:=0x6b9d8589f7) (w:=step40) (by decide +kernel)) root root_reach
theorem locked40 : Locked initialCell40:=lock locked35 reach40 (by unfold Nested;decide +kernel)
def initialCell41 : Box:=⟨0x5b918b,0xd9d3c3,0x7365b0,0x112830d,0xd73b0b13ee,0x20000000000⟩
private def step41 : Word:=⟨0x7e4238,0x5b918b,0x9f1d5d,0x7365b0,0xd73b0b13ee,0x20000000000⟩
private theorem reach41 : Reach initialCell41 := (show (step41.act root)=initialCell41 by decide +kernel) ▸ (computed (depth:=12) (n:=41) (k:=0xd73b0b13ee) (w:=step41) (by decide +kernel)) root root_reach
theorem locked41 : Locked initialCell41:=lock locked40 reach41 (by unfold Nested;decide +kernel)
def initialCell45 : Box:=⟨0x2c8773c,0x69ed833,0xcef73b,0x1ec56d0,0xd73b0b13ee7,0x200000000000⟩
private def step45 : Word:=⟨0x3d660f7,0x2c8773c,0x11d5f95,0xcef73b,0xd73b0b13ee7,0x200000000000⟩
private theorem reach45 : Reach initialCell45 := (show (step45.act root)=initialCell45 by decide +kernel) ▸ (computed (depth:=12) (n:=45) (k:=0xd73b0b13ee7) (w:=step45) (by decide +kernel)) root root_reach
theorem locked45 : Locked initialCell45:=lock locked41 reach45 (by unfold Nested;decide +kernel)
def initialCell49 : Box:=⟨0xd8ec2a1,0x2040653c,0x3976e77,0x88b2f03,0xd73b0b13ee77,0x2000000000000⟩
private def step49 : Word:=⟨0x12b1a29b,0xd8ec2a1,0x4f3c08c,0x3976e77,0xd73b0b13ee77,0x2000000000000⟩
private theorem reach49 : Reach initialCell49 := (show (step49.act root)=initialCell49 by decide +kernel) ▸ (computed (depth:=12) (n:=49) (k:=0xd73b0b13ee77) (w:=step49) (by decide +kernel)) root root_reach
theorem locked49 : Locked initialCell49:=lock locked45 reach49 (by unfold Nested;decide +kernel)
end MinkowskiSeparation.CenterGrowth
