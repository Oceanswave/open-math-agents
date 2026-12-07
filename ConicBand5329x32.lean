import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve85297a0 : Chart := ⟨85297,16963903,18243108,123956780587,14075081127,440041963992644,-53879528157,-6117928574,3822,-731035172294868799,-167,31942143844385947,265599,15,15⟩
private def box85297a0 := curve85297a0.asBox
private theorem pass85297a0 : window curve85297a0 box85297a0 qs29 0 16=true := by decide +kernel
private theorem no85297a0 {u v:ℤ} : ¬ Parameters curve85297a0 u v := by
  apply misses (b:=box85297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85297a0
private def shape85297o0 : Shape 85297:=primeShape curve85297a0 (by
  constructor
  · change Nat.Prime 85297;norm_num
  · decide +kernel) no85297a0
theorem viaConic85297 : PowerfulEuclid.Cube.Primitive.SquareGoal 85297:=squareGoal (by decide +kernel) (clearNorm 85297 85297 (by norm_num) (by decide) (by decide) [shape85297o0] (by decide +kernel))
private def curve85313a0 : Chart := ⟨85313,24854164,1790201,338331394215580508041,168594925641620803002,1390798056649778552129492,132974151809997969152,66262745993885650105,137926926,75394221765295788366663416197457,150018331,82003678645557198107177867044618,265562,15,13⟩
private def box85313a0 := curve85313a0.asBox
private theorem pass85313a0 : window curve85313a0 box85313a0 qs29 0 14=true := by decide +kernel
private theorem no85313a0 {u v:ℤ} : ¬ Parameters curve85313a0 u v := by
  apply misses (b:=box85313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85313a0
private def shape85313o0 : Shape 85313:=primeShape curve85313a0 (by
  constructor
  · change Nat.Prime 85313;norm_num
  · decide +kernel) no85313a0
theorem viaConic85313 : PowerfulEuclid.Cube.Primitive.SquareGoal 85313:=squareGoal (by decide +kernel) (clearNorm 85313 85313 (by norm_num) (by decide) (by decide) [shape85313o0] (by decide +kernel))
private def curve85361a0 : Chart := ⟨85361,18438640,16792841,1744967097111901,20314113703088,7412547901272018508,-102137187305729,-1189034704251,-231971,100646310496975301048566,716568,-310900610077107041491259,265450,22,7⟩
private def box85361a0 := curve85361a0.asBox
private theorem pass85361a0 : window curve85361a0 box85361a0 qs29 0 8=true := by decide +kernel
private theorem no85361a0 {u v:ℤ} : ¬ Parameters curve85361a0 u v := by
  apply misses (b:=box85361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85361a0
private def shape85361o0 : Shape 85361:=primeShape curve85361a0 (by
  constructor
  · change Nat.Prime 85361;norm_num
  · decide +kernel) no85361a0
theorem viaConic85361 : PowerfulEuclid.Cube.Primitive.SquareGoal 85361:=squareGoal (by decide +kernel) (clearNorm 85361 85361 (by norm_num) (by decide) (by decide) [shape85361o0] (by decide +kernel))
private def curve85457a0 : Chart := ⟨85457,4447388,24582607,128922488722509423082159958571903514171489494273,6659240746342264385386131424993035917805129682,177519692623630513482723821300190454772277496930156,18601444613058888100860473433385400628693468989,960821491545431405303451102310421451715505163,-2348114143613980788377,-60142812656258510417006671619616078376559837438675973730593971585163692,-87249893207867387631,-2234752512244987170781100930837409344497423919218529470792157220906763,265226,23,19⟩
private def box85457a0 := curve85457a0.asBox
private theorem pass85457a0 : window curve85457a0 box85457a0 qs29 0 20=true := by decide +kernel
private theorem no85457a0 {u v:ℤ} : ¬ Parameters curve85457a0 u v := by
  apply misses (b:=box85457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85457a0
private def curve85457a1 : Chart := ⟨85457,4447388,24582607,33499662625865617840468361010233603923866735129261920286952910232797,1730360005902770723301484340967353225900973615273112360534011855236,46127327134825362677443896786509823973525982047181477571729399329651066,11706861577340156114831568205784009485136348241153551504730652887125,604695196316049387836178880127333341781798656608877786417830508633,35146973886914018830733017674813,566560481715816174762266604567250343364285306354174972426702488742367375216802933795050822324631172815,-27412666693338374654072988172972,-441885372460910579707866980888615920670367143156650678809120942805318901988087474770270036309134263737,265226,25,17⟩
private def box85457a1 := curve85457a1.asBox
private theorem pass85457a1 : window curve85457a1 box85457a1 qs29 0 18=true := by decide +kernel
private theorem no85457a1 {u v:ℤ} : ¬ Parameters curve85457a1 u v := by
  apply misses (b:=box85457a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85457a1
private def shape85457o0 : Shape 85457:=doubleShape curve85457a0 curve85457a1 97 881 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no85457a0 no85457a1
private def curve85457a2 : Chart := ⟨85457,22459057,10939588,10625076663120059907713843491839219358796573,3469893061274850714800844039134061027304553,38189057953648936659513473863880183660681591236,-2510517228913429204671987348657116942302347,-819874207877914489938771084870793517101930,16516780816431375275,-149037475228305639535246968037088618928022127447658656806358629431,50765719359313750529,-458079254398893941953667336502981035728824459212416190965661077160,265226,28,7⟩
private def box85457a2 := curve85457a2.asBox
private theorem pass85457a2 : window curve85457a2 box85457a2 qs29 0 8=true := by decide +kernel
private theorem no85457a2 {u v:ℤ} : ¬ Parameters curve85457a2 u v := by
  apply misses (b:=box85457a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85457a2
private def curve85457a3 : Chart := ⟨85457,22459057,10939588,568382591246444406881985108655927776666433209653747849935267813549,185620007464144431361808460793210369588899171138265845291209054592,2042902503687127898692500150171902119541583591967190436740243980367749,-233282480566725704635435845065532914486516610979367387434883793391,-76184416009452566666885510458379221750248896004337664092687813979,-6005693118240573040399700272278,5035610545230478855255381178219447894440412235475347359549574273571615191590837909632734900846818023,5116452527354893078772106373261,-4290006464477390362687509127650526809508200436323203672737992747997769738206191843949759244428408759,265226,16,13⟩
private def box85457a3 := curve85457a3.asBox
private theorem pass85457a3 : window curve85457a3 box85457a3 qs29 0 14=true := by decide +kernel
private theorem no85457a3 {u v:ℤ} : ¬ Parameters curve85457a3 u v := by
  apply misses (b:=box85457a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85457a3
private def shape85457o1 : Shape 85457:=doubleShape curve85457a2 curve85457a3 97 881 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no85457a2 no85457a3
theorem viaConic85457 : PowerfulEuclid.Cube.Primitive.SquareGoal 85457:=squareGoal (by decide +kernel) (clearNorm 85457 97 (by norm_num) (by decide) (by decide) [shape85457o0,shape85457o1] (by decide +kernel))
private def curve85601a0 : Chart := ⟨85601,24217076,6385705,11403421895,89041238,55999831324684,-3558729887,-27787599,737,-12879945936382139,989,-17283943732811310,264892,12,11⟩
private def box85601a0 := curve85601a0.asBox
private theorem pass85601a0 : window curve85601a0 box85601a0 qs29 0 12=true := by decide +kernel
private theorem no85601a0 {u v:ℤ} : ¬ Parameters curve85601a0 u v := by
  apply misses (b:=box85601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85601a0
private def shape85601o0 : Shape 85601:=primeShape curve85601a0 (by
  constructor
  · change Nat.Prime 85601;norm_num
  · decide +kernel) no85601a0
theorem viaConic85601 : PowerfulEuclid.Cube.Primitive.SquareGoal 85601:=squareGoal (by decide +kernel) (clearNorm 85601 85601 (by norm_num) (by decide) (by decide) [shape85601o0] (by decide +kernel))
private def shape85649o0 : Shape 85649:=badShape 85649 41 1862993 24996580 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape85649o1 : Shape 85649:=badShape 85649 41 13936340 20834543 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic85649 : PowerfulEuclid.Cube.Primitive.SquareGoal 85649:=squareGoal (by decide +kernel) (clearNorm 85649 41 (by norm_num) (by decide) (by decide) [shape85649o0,shape85649o1] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,0,0,3,5,0,3,7,223,3,43,0,3,53,5,3,23,13,3,5,0,3,19,0,3,47,71,3,7,5,3]
private def accepted : List ℕ:=[85297,85313,85361,85457,85601,85649]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5329+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5329 {b : ℕ} (lo : 85265≤b) (hi : b<85777) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5329,by omega⟩
  have eq : 16*(5329+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic85297
  · exact viaConic85313
  · exact viaConic85361
  · exact viaConic85457
  · exact viaConic85601
  · exact viaConic85649
#print axioms conicRange5329
end PrimeQuartic191889.AllSmall
