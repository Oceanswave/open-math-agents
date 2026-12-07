import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve106273a0 : Chart := ⟨106273,23687479,25281324,2172541451,721734273,4492489844272,-685978763,-227887198,60,-85110071195519,-539,764572139573079,225222,101,3⟩
private def box106273a0 := curve106273a0.asBox
private theorem pass106273a0 : window curve106273a0 box106273a0 qs29 0 4=true := by decide +kernel
private theorem no106273a0 {u v:ℤ} : ¬ Parameters curve106273a0 u v := by
  apply misses (b:=box106273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106273a0
private def shape106273o0 : Shape 106273:=primeShape curve106273a0 (by
  constructor
  · change Nat.Prime 106273;norm_num
  · decide +kernel) no106273a0
theorem viaConic106273 : PowerfulEuclid.Cube.Primitive.SquareGoal 106273:=squareGoal (by decide +kernel) (clearNorm 106273 106273 (by norm_num) (by decide) (by decide) [shape106273o0] (by decide +kernel))
private def curve106321a0 : Chart := ⟨106321,22698244,26204175,34977991290783757,433451782656000,164230170552719252134,-13632385187971867,-168934276770107,465581,-29800611525846505609699539,-3913853,250515405100871649659327528,225145,23,5⟩
private def box106321a0 := curve106321a0.asBox
private theorem pass106321a0 : window curve106321a0 box106321a0 qs29 0 6=true := by decide +kernel
private theorem no106321a0 {u v:ℤ} : ¬ Parameters curve106321a0 u v := by
  apply misses (b:=box106321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106321a0
private def shape106321o0 : Shape 106321:=primeShape curve106321a0 (by
  constructor
  · change Nat.Prime 106321;norm_num
  · decide +kernel) no106321a0
theorem viaConic106321 : PowerfulEuclid.Cube.Primitive.SquareGoal 106321:=squareGoal (by decide +kernel) (clearNorm 106321 106321 (by norm_num) (by decide) (by decide) [shape106321o0] (by decide +kernel))
private def shape106369o0 : Shape 106369:=badShape 106369 17 19103553 28957760 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape106369o1 : Shape 106369:=badShape 106369 17 21923928 26885665 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic106369 : PowerfulEuclid.Cube.Primitive.SquareGoal 106369:=squareGoal (by decide +kernel) (clearNorm 106369 17 (by norm_num) (by decide) (by decide) [shape106369o0,shape106369o1] (by decide +kernel))
private def curve106417a0 : Chart := ⟨106417,25334668,23733567,1040508710451212104,25357652513251011,5114693193419621433842,69935751424842725,1704364860256894,2633531,905339664082163193793575483,26479307,9102899075237190081514354622,224993,32,3⟩
private def box106417a0 := curve106417a0.asBox
private theorem pass106417a0 : window curve106417a0 box106417a0 qs29 0 4=true := by decide +kernel
private theorem no106417a0 {u v:ℤ} : ¬ Parameters curve106417a0 u v := by
  apply misses (b:=box106417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106417a0
private def shape106417o0 : Shape 106417:=primeShape curve106417a0 (by
  constructor
  · change Nat.Prime 106417;norm_num
  · decide +kernel) no106417a0
theorem viaConic106417 : PowerfulEuclid.Cube.Primitive.SquareGoal 106417:=squareGoal (by decide +kernel) (clearNorm 106417 106417 (by norm_num) (by decide) (by decide) [shape106417o0] (by decide +kernel))
private def curve106433a0 : Chart := ⟨106433,22716601,26260756,37167408872996171,3095544246242625,158494879149571724096,-7490096031213247,-623824053822394,75539,-2412745792106581745852239,-2321939,74163657869155857403227498,224968,13,11⟩
private def box106433a0 := curve106433a0.asBox
private theorem pass106433a0 : window curve106433a0 box106433a0 qs29 0 12=true := by decide +kernel
private theorem no106433a0 {u v:ℤ} : ¬ Parameters curve106433a0 u v := by
  apply misses (b:=box106433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106433a0
private def shape106433o0 : Shape 106433:=primeShape curve106433a0 (by
  constructor
  · change Nat.Prime 106433;norm_num
  · decide +kernel) no106433a0
theorem viaConic106433 : PowerfulEuclid.Cube.Primitive.SquareGoal 106433:=squareGoal (by decide +kernel) (clearNorm 106433 106433 (by norm_num) (by decide) (by decide) [shape106433o0] (by decide +kernel))
private def curve106481a0 : Chart := ⟨106481,16060385,30811804,22333258254496369429767166287780229018971,3468640468340624847761824071873941124032,55168307971824285242068930497655719540006613,7953349796133564119671584211795044948871,1235256882241236238731587075945562383763,25735595771383008,505617254728584258094985782112885413354284977746940342726653,-4363874583386340853,-85735349064082433531305090973237743816018201929336641727027751,224892,53,4⟩
private def box106481a0 := curve106481a0.asBox
private theorem pass106481a0 : window curve106481a0 box106481a0 qs29 0 5=true := by decide +kernel
private theorem no106481a0 {u v:ℤ} : ¬ Parameters curve106481a0 u v := by
  apply misses (b:=box106481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106481a0
private def curve106481a1 : Chart := ⟨106481,16060385,30811804,85998934296501626926906222787403454177042379708777706811057626387,13356733725808020636356456772923128969761317852636102917900993856,212437237704126194200381968254019799701083752148323878329318598891677,9044341674999711522735378911819912583428881255524299229223273285,1404701865975492933059549287853189456244015663661274755385469403,-1344661500353674940339171607031,-30041907698488041897472315450684189392899695378816939870126758592805975777685416835144851507070236,2218893209902372038940288704665,49573654772711164738051988845100505386286270451272439677598026850409948387309096790037958252011869,224892,15,14⟩
private def box106481a1 := curve106481a1.asBox
private theorem pass106481a1 : window curve106481a1 box106481a1 qs29 0 15=true := by decide +kernel
private theorem no106481a1 {u v:ℤ} : ¬ Parameters curve106481a1 u v := by
  apply misses (b:=box106481a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106481a1
private def shape106481o0 : Shape 106481:=doubleShape curve106481a0 curve106481a1 233 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no106481a0 no106481a1
private def curve106481a2 : Chart := ⟨106481,27685460,20995679,1463305071752775337878237800183157847018460099,454807882829815758878497022286630319805014168,5060520887737615301235393084161592037650380636642,161409286910709702767657737940432814103462409,50167403548323648762843890615113430380407987,-43809470854740757785,-24454392047874739338478238477196929493584699236932943847599135776868,-1407972323533063364783,-785928396770598481281055045665379686097607284476000200952551180301797,224892,105,1⟩
private def box106481a2 := curve106481a2.asBox
private theorem pass106481a2 : window curve106481a2 box106481a2 qs29 0 2=true := by decide +kernel
private theorem no106481a2 {u v:ℤ} : ¬ Parameters curve106481a2 u v := by
  apply misses (b:=box106481a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106481a2
private def curve106481a3 : Chart := ⟨106481,27685460,20995679,36204599227973291899011337359786607021470482408782937642633801573310483,11252702831032393606837257026491867417436556291985603207035188720083960,125205696448431309553962699433472211846419809142177025712161488315282954450,-15350845569783675899515568920863392976457969472443438193689591460716546,-4771175681690196892517679224746132668169023859414585319280968365624373,1321953984465662706063763313983966,-70179292365418135750942044873846158545163897061543074883346570815942068436596264427900541642422003074092785,912303577539305416470273363189473,-48431957728110203529852458503393429481636979168785082629114500513012155480075424483897778091857919871437991,224892,16,11⟩
private def box106481a3 := curve106481a3.asBox
private theorem pass106481a3 : window curve106481a3 box106481a3 qs29 0 12=true := by decide +kernel
private theorem no106481a3 {u v:ℤ} : ¬ Parameters curve106481a3 u v := by
  apply misses (b:=box106481a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106481a3
private def shape106481o1 : Shape 106481:=doubleShape curve106481a2 curve106481a3 233 457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no106481a2 no106481a3
theorem viaConic106481 : PowerfulEuclid.Cube.Primitive.SquareGoal 106481:=squareGoal (by decide +kernel) (clearNorm 106481 233 (by norm_num) (by decide) (by decide) [shape106481o0,shape106481o1] (by decide +kernel))
private def curve106657a0 : Chart := ⟨106657,32378292,12843127,2176948637936711,1115772131466,12384736811463396924,-337104425002803,-172779328027,-68303,130991414452933621979478,-2202746,4224423732786872085864563,224613,77,1⟩
private def box106657a0 := curve106657a0.asBox
private theorem pass106657a0 : window curve106657a0 box106657a0 qs29 0 2=true := by decide +kernel
private theorem no106657a0 {u v:ℤ} : ¬ Parameters curve106657a0 u v := by
  apply misses (b:=box106657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106657a0
private def shape106657o0 : Shape 106657:=primeShape curve106657a0 (by
  constructor
  · change Nat.Prime 106657;norm_num
  · decide +kernel) no106657a0
theorem viaConic106657 : PowerfulEuclid.Cube.Primitive.SquareGoal 106657:=squareGoal (by decide +kernel) (clearNorm 106657 106657 (by norm_num) (by decide) (by decide) [shape106657o0] (by decide +kernel))
private def curve106721a0 : Chart := ⟨106721,28016300,20750231,2799,100,14408150,-28,-1,0,1,1,-144134,224512,17,7⟩
private def box106721a0 := curve106721a0.asBox
private theorem pass106721a0 : window curve106721a0 box106721a0 qs29 0 8=true := by decide +kernel
private theorem no106721a0 {u v:ℤ} : ¬ Parameters curve106721a0 u v := by
  apply misses (b:=box106721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106721a0
private def shape106721o0 : Shape 106721:=primeShape curve106721a0 (by
  constructor
  · change Nat.Prime 106721;norm_num
  · decide +kernel) no106721a0
theorem viaConic106721 : PowerfulEuclid.Cube.Primitive.SquareGoal 106721:=squareGoal (by decide +kernel) (clearNorm 106721 106721 (by norm_num) (by decide) (by decide) [shape106721o0] (by decide +kernel))
private def curve106753a0 : Chart := ⟨106753,21564504,27414431,2843026751029,23461717068,13062638170148748,-83866526010,-692097851,-2227,858141335414547840,-79354,30577883938251472517,224462,60,2⟩
private def box106753a0 := curve106753a0.asBox
private theorem pass106753a0 : window curve106753a0 box106753a0 qs29 0 3=true := by decide +kernel
private theorem no106753a0 {u v:ℤ} : ¬ Parameters curve106753a0 u v := by
  apply misses (b:=box106753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106753a0
private def shape106753o0 : Shape 106753:=primeShape curve106753a0 (by
  constructor
  · change Nat.Prime 106753;norm_num
  · decide +kernel) no106753a0
theorem viaConic106753 : PowerfulEuclid.Cube.Primitive.SquareGoal 106753:=squareGoal (by decide +kernel) (clearNorm 106753 106753 (by norm_num) (by decide) (by decide) [shape106753o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,157,3,0,7,3,0,5,3,0,0,3,5,0,3,11,307,3,7,197,3,19,5,3,0,7,3,5,0,3,0]
private def accepted : List ℕ:=[106273,106321,106369,106417,106433,106481,106657,106721,106753]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6641+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6641 {b : ℕ} (lo : 106257≤b) (hi : b<106769) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6641,by omega⟩
  have eq : 16*(6641+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic106273
  · exact viaConic106321
  · exact viaConic106369
  · exact viaConic106417
  · exact viaConic106433
  · exact viaConic106481
  · exact viaConic106657
  · exact viaConic106721
  · exact viaConic106753
#print axioms conicRange6641
end PrimeQuartic191889.AllSmall
