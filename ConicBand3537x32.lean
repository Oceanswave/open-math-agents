import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve56593a0 : Chart := ⟨56593,11759176,6555609,15059384347384192555448495619970065203,7019326102871066974194756719545894636,26485388036479159808892590729588411336712,-6489030367641087118294354095295050273,-3024600421319208266556988076741509609,-7362998025137720,84029854816840721910540522088587880762400722124359217801,116070135157974759,-1324644740172026442385580705809192939628767563493564521068,361290,78,8⟩
private def box56593a0 := curve56593a0.asBox
private theorem pass56593a0 : window curve56593a0 box56593a0 qs29 0 9=true := by decide +kernel
private theorem no56593a0 {u v:ℤ} : ¬ Parameters curve56593a0 u v := by
  apply misses (b:=box56593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56593a0
private def curve56593a1 : Chart := ⟨56593,11759176,6555609,2007552280024793688924909676984733378719907454085727363,935739721511410397708249398869834011866127190648279180,3530742024993711224262643504478446385174287543561123587232,674866661409685446464985929638701418997810797491460120,314561940970740350120509815349211933582386667759615627,3986675857946075207919872,4731817908325132426289426156574609274263004255013515515527320979436746918353529185,-20198288464646389151951265,-23973512389785940375590404211669011457790557097301770874213830870408106790849933367,361290,32,19⟩
private def box56593a1 := curve56593a1.asBox
private theorem pass56593a1 : window curve56593a1 box56593a1 qs29 0 20=true := by decide +kernel
private theorem no56593a1 {u v:ℤ} : ¬ Parameters curve56593a1 u v := by
  apply misses (b:=box56593a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56593a1
private def shape56593o0 : Shape 56593:=doubleShape curve56593a0 curve56593a1 17 3329 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no56593a0 no56593a1
private def shape56593o1 : Shape 56593:=badShape 56593 17 7707024 11038841 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic56593 : PowerfulEuclid.Cube.Primitive.SquareGoal 56593:=squareGoal (by decide +kernel) (clearNorm 56593 17 (by norm_num) (by decide) (by decide) [shape56593o0,shape56593o1] (by decide +kernel))
private def curve56737a0 : Chart := ⟨56737,11661327,6830432,224,9,746079,-25,-1,0,1,1,-83278,360602,73,4⟩
private def box56737a0 := curve56737a0.asBox
private theorem pass56737a0 : window curve56737a0 box56737a0 qs29 0 5=true := by decide +kernel
private theorem no56737a0 {u v:ℤ} : ¬ Parameters curve56737a0 u v := by
  apply misses (b:=box56737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56737a0
private def shape56737o0 : Shape 56737:=primeShape curve56737a0 (by
  constructor
  · change Nat.Prime 56737;norm_num
  · decide +kernel) no56737a0
theorem viaConic56737 : PowerfulEuclid.Cube.Primitive.SquareGoal 56737:=squareGoal (by decide +kernel) (clearNorm 56737 56737 (by norm_num) (by decide) (by decide) [shape56737o0] (by decide +kernel))
private def curve56897a0 : Chart := ⟨56897,10788127,8234512,12531148083261736,30234741944641,41082921842454081391,1181410635767255,2850468725271,126878,491425469928515199291367,3093201,11980625128141625364233797,359841,31,9⟩
private def box56897a0 := curve56897a0.asBox
private theorem pass56897a0 : window curve56897a0 box56897a0 qs29 0 10=true := by decide +kernel
private theorem no56897a0 {u v:ℤ} : ¬ Parameters curve56897a0 u v := by
  apply misses (b:=box56897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56897a0
private def shape56897o0 : Shape 56897:=primeShape curve56897a0 (by
  constructor
  · change Nat.Prime 56897;norm_num
  · decide +kernel) no56897a0
theorem viaConic56897 : PowerfulEuclid.Cube.Primitive.SquareGoal 56897:=squareGoal (by decide +kernel) (clearNorm 56897 56897 (by norm_num) (by decide) (by decide) [shape56897o0] (by decide +kernel))
private def curve56929a0 : Chart := ⟨56929,8048367,10941920,75357524311,349929,213785263999560,-12891766145,-59864,3207,-117290414993702746,1768,-64661507236939961,359689,23,15⟩
private def box56929a0 := curve56929a0.asBox
private theorem pass56929a0 : window curve56929a0 box56929a0 qs29 0 16=true := by decide +kernel
private theorem no56929a0 {u v:ℤ} : ¬ Parameters curve56929a0 u v := by
  apply misses (b:=box56929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56929a0
private def shape56929o0 : Shape 56929:=primeShape curve56929a0 (by
  constructor
  · change Nat.Prime 56929;norm_num
  · decide +kernel) no56929a0
theorem viaConic56929 : PowerfulEuclid.Cube.Primitive.SquareGoal 56929:=squareGoal (by decide +kernel) (clearNorm 56929 56929 (by norm_num) (by decide) (by decide) [shape56929o0] (by decide +kernel))
private def curve56993a0 : Chart := ⟨56993,10759241,8328476,19451042046870317,33054512494000,63717836261580053543,-7225776705673413,-12279266366347,-1901677,45013153289555978897031957,74508,-1763622331919793359051015,359386,19,15⟩
private def box56993a0 := curve56993a0.asBox
private theorem pass56993a0 : window curve56993a0 box56993a0 qs29 0 16=true := by decide +kernel
private theorem no56993a0 {u v:ℤ} : ¬ Parameters curve56993a0 u v := by
  apply misses (b:=box56993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56993a0
private def shape56993o0 : Shape 56993:=primeShape curve56993a0 (by
  constructor
  · change Nat.Prime 56993;norm_num
  · decide +kernel) no56993a0
theorem viaConic56993 : PowerfulEuclid.Cube.Primitive.SquareGoal 56993:=squareGoal (by decide +kernel) (clearNorm 56993 56993 (by norm_num) (by decide) (by decide) [shape56993o0] (by decide +kernel))
private def curve57041a0 : Chart := ⟨57041,13297336,2962055,8359019236421807701,6267389337829264500,9820707498708833617144,-3813501695991419316,-2859270829897199699,-13895127,62254953904431423884181116917,-22985822,102984397988263491266278873825,359160,47,22⟩
private def box57041a0 := curve57041a0.asBox
private theorem pass57041a0 : window curve57041a0 box57041a0 qs29 0 23=true := by decide +kernel
private theorem no57041a0 {u v:ℤ} : ¬ Parameters curve57041a0 u v := by
  apply misses (b:=box57041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57041a0
private def shape57041o0 : Shape 57041:=primeShape curve57041a0 (by
  constructor
  · change Nat.Prime 57041;norm_num
  · decide +kernel) no57041a0
theorem viaConic57041 : PowerfulEuclid.Cube.Primitive.SquareGoal 57041:=squareGoal (by decide +kernel) (clearNorm 57041 57041 (by norm_num) (by decide) (by decide) [shape57041o0] (by decide +kernel))
private def curve57073a0 : Chart := ⟨57073,10225864,9018711,862315642507512658,17900972992920875,2705942499192603625086,141135453875575947,2929857494900197,-9632439,-4266037718633112076307363591,10474474,4638960201755946545040928465,359009,20,15⟩
private def box57073a0 := curve57073a0.asBox
private theorem pass57073a0 : window curve57073a0 box57073a0 qs29 0 16=true := by decide +kernel
private theorem no57073a0 {u v:ℤ} : ¬ Parameters curve57073a0 u v := by
  apply misses (b:=box57073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57073a0
private def shape57073o0 : Shape 57073:=primeShape curve57073a0 (by
  constructor
  · change Nat.Prime 57073;norm_num
  · decide +kernel) no57073a0
theorem viaConic57073 : PowerfulEuclid.Cube.Primitive.SquareGoal 57073:=squareGoal (by decide +kernel) (clearNorm 57073 57073 (by norm_num) (by decide) (by decide) [shape57073o0] (by decide +kernel))
private def curve57089a0 : Chart := ⟨57089,13126700,3708313,1953,100,6963350,332,17,0,1,1,1183733,358933,22,11⟩
private def box57089a0 := curve57089a0.asBox
private theorem pass57089a0 : window curve57089a0 box57089a0 qs29 0 12=true := by decide +kernel
private theorem no57089a0 {u v:ℤ} : ¬ Parameters curve57089a0 u v := by
  apply misses (b:=box57089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57089a0
private def shape57089o0 : Shape 57089:=primeShape curve57089a0 (by
  constructor
  · change Nat.Prime 57089;norm_num
  · decide +kernel) no57089a0
theorem viaConic57089 : PowerfulEuclid.Cube.Primitive.SquareGoal 57089:=squareGoal (by decide +kernel) (clearNorm 57089 57089 (by norm_num) (by decide) (by decide) [shape57089o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,7,3,13,53,3,83,5,3,0,19,3,5,79,3,7,13,3,11,0,3,0,5,3,227,0,3,5,0,3,0,0]
private def accepted : List ℕ:=[56593,56737,56897,56929,56993,57041,57073,57089]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3537+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3537 {b : ℕ} (lo : 56593≤b) (hi : b<57105) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3537,by omega⟩
  have eq : 16*(3537+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic56593
  · exact viaConic56737
  · exact viaConic56897
  · exact viaConic56929
  · exact viaConic56993
  · exact viaConic57041
  · exact viaConic57073
  · exact viaConic57089
#print axioms conicRange3537
end PrimeQuartic191889.AllSmall
