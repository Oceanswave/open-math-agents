import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve26993a0 : Chart := ⟨26993,1976704,3969929,40394735,3241792,46528999328,-16728543,-1342513,62,-1194672194095,-97,1869083916568,629491,57,25⟩
private def box26993a0 := curve26993a0.asBox
private theorem pass26993a0 : window curve26993a0 box26993a0 qs29 0 26=true := by decide +kernel
private theorem no26993a0 {u v:ℤ} : ¬ Parameters curve26993a0 u v := by
  apply misses (b:=box26993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26993a0
private def shape26993o0 : Shape 26993:=primeShape curve26993a0 (by
  constructor
  · change Nat.Prime 26993;norm_num
  · decide +kernel) no26993a0
theorem viaConic26993 : PowerfulEuclid.Cube.Primitive.SquareGoal 26993:=squareGoal (by decide +kernel) (clearNorm 26993 26993 (by norm_num) (by decide) (by decide) [shape26993o0] (by decide +kernel))
private def curve27073a0 : Chart := ⟨27073,4116609,1701944,33177478873,15145569,67302495000216,-3489725634,-1593065,-1459,10328431145715316,4412,-31233062518777227,628096,48,16⟩
private def box27073a0 := curve27073a0.asBox
private theorem pass27073a0 : window curve27073a0 box27073a0 qs29 0 17=true := by decide +kernel
private theorem no27073a0 {u v:ℤ} : ¬ Parameters curve27073a0 u v := by
  apply misses (b:=box27073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27073a0
private def shape27073o0 : Shape 27073:=primeShape curve27073a0 (by
  constructor
  · change Nat.Prime 27073;norm_num
  · decide +kernel) no27073a0
theorem viaConic27073 : PowerfulEuclid.Cube.Primitive.SquareGoal 27073:=squareGoal (by decide +kernel) (clearNorm 27073 27073 (by norm_num) (by decide) (by decide) [shape27073o0] (by decide +kernel))
private def curve27217a0 : Chart := ⟨27217,3547313,2752812,1357442731212892590583729956151882081789,322160416148734276216522044860707248776,1939227856190256317259703285053721625398443,-348619933230637755738733840857684259278,-82737591932865119517562069142288321243,113156598854276339,-56355904622230285543711003951830699618234787712081907862585,964412662050232039,-480310901434628209640330154611263948698485747390603225512144,625602,54,23⟩
private def box27217a0 := curve27217a0.asBox
private theorem pass27217a0 : window curve27217a0 box27217a0 qs29 0 24=true := by decide +kernel
private theorem no27217a0 {u v:ℤ} : ¬ Parameters curve27217a0 u v := by
  apply misses (b:=box27217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27217a0
private def curve27217a1 : Chart := ⟨27217,3547313,2752812,2763489760560166250536258346222564750992790507537898837,655856037651281006514255498402221533493652689843392856,3947891282178130320115971820619054652921941291232305874899,-820747616258958944216804626141674863747651516607545066,-194787144571225669417324234960807945460625064988051635,7795766054120572802237146,-9140622062494041369553243552148823520717303063484743864073455381965464697143366765,32167798291134992559265293,-37717099861711547803728663018652307253416541325541445981548023173840559218676321364,625602,38,35⟩
private def box27217a1 := curve27217a1.asBox
private theorem pass27217a1 : window curve27217a1 box27217a1 qs29 0 36=true := by decide +kernel
private theorem no27217a1 {u v:ℤ} : ¬ Parameters curve27217a1 u v := by
  apply misses (b:=box27217a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27217a1
private def shape27217o0 : Shape 27217:=doubleShape curve27217a0 curve27217a1 17 1601 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no27217a0 no27217a1
private def shape27217o1 : Shape 27217:=badShape 27217 17 3096207 3251908 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic27217 : PowerfulEuclid.Cube.Primitive.SquareGoal 27217:=squareGoal (by decide +kernel) (clearNorm 27217 17 (by norm_num) (by decide) (by decide) [shape27217o0,shape27217o1] (by decide +kernel))
private def shape27233o0 : Shape 27233:=badShape 27233 113 875716 4407959 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape27233o1 : Shape 27233:=badShape 27233 113 907351 4401556 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic27233 : PowerfulEuclid.Cube.Primitive.SquareGoal 27233:=squareGoal (by decide +kernel) (clearNorm 27233 113 (by norm_num) (by decide) (by decide) [shape27233o0,shape27233o1] (by decide +kernel))
private def curve27281a0 : Chart := ⟨27281,3289120,3079879,1433793775485643,435562905299920,1513554273262786720,126021355322637,38283209616787,-47865,-6367566909680180990579,-3319066,-441541310616203062773991,624501,286,5⟩
private def box27281a0 := curve27281a0.asBox
private theorem pass27281a0 : window curve27281a0 box27281a0 qs29 0 6=true := by decide +kernel
private theorem no27281a0 {u v:ℤ} : ¬ Parameters curve27281a0 u v := by
  apply misses (b:=box27281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27281a0
private def shape27281o0 : Shape 27281:=primeShape curve27281a0 (by
  constructor
  · change Nat.Prime 27281;norm_num
  · decide +kernel) no27281a0
theorem viaConic27281 : PowerfulEuclid.Cube.Primitive.SquareGoal 27281:=squareGoal (by decide +kernel) (clearNorm 27281 27281 (by norm_num) (by decide) (by decide) [shape27281o0] (by decide +kernel))
private def curve27329a0 : Chart := ⟨27329,4230655,1585208,24606194182915,1428241565547,49411161183254920,-1644808270578,-95471226551,-16154,53355104244975502643,-140741,464853951129261930016,623678,181,4⟩
private def box27329a0 := curve27329a0.asBox
private theorem pass27329a0 : window curve27329a0 box27329a0 qs29 0 5=true := by decide +kernel
private theorem no27329a0 {u v:ℤ} : ¬ Parameters curve27329a0 u v := by
  apply misses (b:=box27329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27329a0
private def shape27329o0 : Shape 27329:=primeShape curve27329a0 (by
  constructor
  · change Nat.Prime 27329;norm_num
  · decide +kernel) no27329a0
theorem viaConic27329 : PowerfulEuclid.Cube.Primitive.SquareGoal 27329:=squareGoal (by decide +kernel) (clearNorm 27329 27329 (by norm_num) (by decide) (by decide) [shape27329o0] (by decide +kernel))
private def curve27361a0 : Chart := ⟨27361,3849065,2380716,10676893410890759140783533,5229181074715200497135,20940684675462250352197834160,-10565269193262347054771,-5174511310408385548,-16431179377,340482875359384384833033840788149277,-115209777514,2387348796909288818155879160592744627,623131,59,14⟩
private def box27361a0 := curve27361a0.asBox
private theorem pass27361a0 : window curve27361a0 box27361a0 qs29 0 15=true := by decide +kernel
private theorem no27361a0 {u v:ℤ} : ¬ Parameters curve27361a0 u v := by
  apply misses (b:=box27361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27361a0
private def shape27361o0 : Shape 27361:=primeShape curve27361a0 (by
  constructor
  · change Nat.Prime 27361;norm_num
  · decide +kernel) no27361a0
theorem viaConic27361 : PowerfulEuclid.Cube.Primitive.SquareGoal 27361:=squareGoal (by decide +kernel) (clearNorm 27361 27361 (by norm_num) (by decide) (by decide) [shape27361o0] (by decide +kernel))
private def ws : Array ℕ:=#[13,3,7,5,3,53,0,3,5,7,3,0,103,3,37,11,3,101,5,3,0,0,3,5,0,3,11,0,3,0,7,3]
private def accepted : List ℕ:=[26993,27073,27217,27233,27281,27329,27361]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1681+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1681 {b : ℕ} (lo : 26897≤b) (hi : b<27409) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1681,by omega⟩
  have eq : 16*(1681+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic26993
  · exact viaConic27073
  · exact viaConic27217
  · exact viaConic27233
  · exact viaConic27281
  · exact viaConic27329
  · exact viaConic27361
#print axioms conicRange1681
end PrimeQuartic191889.AllSmall
