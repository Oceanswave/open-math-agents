import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve78193a0 : Chart := ⟨78193,17522164,13078881,99660450950099,48070669272318,90711348822165412,-33082149634479,-15956992555579,11327,-341073045343732240160,-149877,4513022408138302900897,283499,78,11⟩
private def box78193a0 := curve78193a0.asBox
private theorem pass78193a0 : window curve78193a0 box78193a0 qs29 0 12=true := by decide +kernel
private theorem no78193a0 {u v:ℤ} : ¬ Parameters curve78193a0 u v := by
  apply misses (b:=box78193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78193a0
private def shape78193o0 : Shape 78193:=primeShape curve78193a0 (by
  constructor
  · change Nat.Prime 78193;norm_num
  · decide +kernel) no78193a0
theorem viaConic78193 : PowerfulEuclid.Cube.Primitive.SquareGoal 78193:=squareGoal (by decide +kernel) (clearNorm 78193 78193 (by norm_num) (by decide) (by decide) [shape78193o0] (by decide +kernel))
private def curve78241a0 : Chart := ⟨78241,4662460,21382839,198919862980813003939,1035225626386113180,419139355699421024784590,85146203754076995262,443120816568308899,52867016,9484848049595699630492693122657,76065121,13646809847544845229643413049656,283369,45,6⟩
private def box78241a0 := curve78241a0.asBox
private theorem pass78241a0 : window curve78241a0 box78241a0 qs29 0 7=true := by decide +kernel
private theorem no78241a0 {u v:ℤ} : ¬ Parameters curve78241a0 u v := by
  apply misses (b:=box78241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78241a0
private def shape78241o0 : Shape 78241:=primeShape curve78241a0 (by
  constructor
  · change Nat.Prime 78241;norm_num
  · decide +kernel) no78241a0
theorem viaConic78241 : PowerfulEuclid.Cube.Primitive.SquareGoal 78241:=squareGoal (by decide +kernel) (clearNorm 78241 78241 (by norm_num) (by decide) (by decide) [shape78241o0] (by decide +kernel))
private def curve78401a0 : Chart := ⟨78401,21951160,235199,1653067,301796,7599368612,210547,38439,9,8711212775,16,15486600489,282935,23,6⟩
private def box78401a0 := curve78401a0.asBox
private theorem pass78401a0 : window curve78401a0 box78401a0 qs29 0 7=true := by decide +kernel
private theorem no78401a0 {u v:ℤ} : ¬ Parameters curve78401a0 u v := by
  apply misses (b:=box78401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78401a0
private def shape78401o0 : Shape 78401:=primeShape curve78401a0 (by
  constructor
  · change Nat.Prime 78401;norm_num
  · decide +kernel) no78401a0
theorem viaConic78401 : PowerfulEuclid.Cube.Primitive.SquareGoal 78401:=squareGoal (by decide +kernel) (clearNorm 78401 78401 (by norm_num) (by decide) (by decide) [shape78401o0] (by decide +kernel))
private def curve78433a0 : Chart := ⟨78433,21859596,2158039,598459351078720321700779902158116867106069879,536323458952916162442917786374113660364875150,394986488323130255492208583958493937047667394856,-79095262698134760994692003011069683839749876,-70883084708410312955420897033394141474542881,30031864049614602446,-1567762760515714875392103130637420792828188285419318090086374240921,-294507641430229948461,15374274209514305213797091506568139156172668002745565214218960535230,282848,134,12⟩
private def box78433a0 := curve78433a0.asBox
private theorem pass78433a0 : window curve78433a0 box78433a0 qs29 0 13=true := by decide +kernel
private theorem no78433a0 {u v:ℤ} : ¬ Parameters curve78433a0 u v := by
  apply misses (b:=box78433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78433a0
private def curve78433a1 : Chart := ⟨78433,21859596,2158039,41475910484788313904306164200270635767850665621564923068722117402,37169615169893736971872363630073276372945884965096658959028552275,27374330776108518865810708891420195059926971196032823592623316365328,13822447537015832306707107985118655814251356522742664885820913971,12387312289271043441466092280046046901677288967184910022863973913,287823659589732180569741084228,2625784154953773595593498835767039163164250346303669155896671615639687138239408928200747829474573,-2062914479678808160371646774667,-18819745956557077252172437185501661709002088322959019697624263035149987905715310129967981828389764,282848,124,13⟩
private def box78433a1 := curve78433a1.asBox
private theorem pass78433a1 : window curve78433a1 box78433a1 qs29 0 14=true := by decide +kernel
private theorem no78433a1 {u v:ℤ} : ¬ Parameters curve78433a1 u v := by
  apply misses (b:=box78433a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78433a1
private def shape78433o0 : Shape 78433:=doubleShape curve78433a0 curve78433a1 41 1913 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no78433a0 no78433a1
private def shape78433o1 : Shape 78433:=badShape 78433 41 11770876 18545769 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic78433 : PowerfulEuclid.Cube.Primitive.SquareGoal 78433:=squareGoal (by decide +kernel) (clearNorm 78433 41 (by norm_num) (by decide) (by decide) [shape78433o0,shape78433o1] (by decide +kernel))
private def curve78497a0 : Chart := ⟨78497,21787337,2998852,437923013231008272343,888241928011510363,2043514246489202052593668,-96111499668924175468,-194943543021725781,-151074655,67755860682565712480983393858707,-226529858,101596958795566297496995746316091,282675,19,6⟩
private def box78497a0 := curve78497a0.asBox
private theorem pass78497a0 : window curve78497a0 box78497a0 qs29 0 7=true := by decide +kernel
private theorem no78497a0 {u v:ℤ} : ¬ Parameters curve78497a0 u v := by
  apply misses (b:=box78497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78497a0
private def shape78497o0 : Shape 78497:=primeShape curve78497a0 (by
  constructor
  · change Nat.Prime 78497;norm_num
  · decide +kernel) no78497a0
theorem viaConic78497 : PowerfulEuclid.Cube.Primitive.SquareGoal 78497:=squareGoal (by decide +kernel) (clearNorm 78497 78497 (by norm_num) (by decide) (by decide) [shape78497o0] (by decide +kernel))
private def curve78577a0 : Chart := ⟨78577,19036548,11080223,503522243158126,31120962947811,2112044273326564272,-166048447940783,-10262878484762,-254988,177598347550454604449123,-51047,35554076456178550336935,282459,16,11⟩
private def box78577a0 := curve78577a0.asBox
private theorem pass78577a0 : window curve78577a0 box78577a0 qs29 0 12=true := by decide +kernel
private theorem no78577a0 {u v:ℤ} : ¬ Parameters curve78577a0 u v := by
  apply misses (b:=box78577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78577a0
private def shape78577o0 : Shape 78577:=primeShape curve78577a0 (by
  constructor
  · change Nat.Prime 78577;norm_num
  · decide +kernel) no78577a0
theorem viaConic78577 : PowerfulEuclid.Cube.Primitive.SquareGoal 78577:=squareGoal (by decide +kernel) (clearNorm 78577 78577 (by norm_num) (by decide) (by decide) [shape78577o0] (by decide +kernel))
private def curve78593a0 : Chart := ⟨78593,20787536,7303169,546454955967219152595299,282529956566623298240818,1514275648129991861268371734,-54649283210576688542600,-28254953941359347798501,-6719082134,1017524767589196638157416669349202301,-5706405307,864166952862989558425904067596348309,282416,19,17⟩
private def box78593a0 := curve78593a0.asBox
private theorem pass78593a0 : window curve78593a0 box78593a0 qs29 0 18=true := by decide +kernel
private theorem no78593a0 {u v:ℤ} : ¬ Parameters curve78593a0 u v := by
  apply misses (b:=box78593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78593a0
private def shape78593o0 : Shape 78593:=primeShape curve78593a0 (by
  constructor
  · change Nat.Prime 78593;norm_num
  · decide +kernel) no78593a0
theorem viaConic78593 : PowerfulEuclid.Cube.Primitive.SquareGoal 78593:=squareGoal (by decide +kernel) (clearNorm 78593 78593 (by norm_num) (by decide) (by decide) [shape78593o0] (by decide +kernel))
private def ws : Array ℕ:=#[29,7,3,5,47,3,0,197,3,0,139,3,79,5,3,7,11,3,5,0,3,0,7,3,13,0,3,11,5,3,0,0]
private def accepted : List ℕ:=[78193,78241,78401,78433,78497,78577,78593]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4881+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4881 {b : ℕ} (lo : 78097≤b) (hi : b<78609) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4881,by omega⟩
  have eq : 16*(4881+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic78193
  · exact viaConic78241
  · exact viaConic78401
  · exact viaConic78433
  · exact viaConic78497
  · exact viaConic78577
  · exact viaConic78593
#print axioms conicRange4881
end PrimeQuartic191889.AllSmall
