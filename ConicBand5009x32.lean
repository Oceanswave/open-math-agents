import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve80177a0 : Chart := ⟨80177,22018007,5532928,2304,121,10652389,-457,-24,0,1,1,-2112909,278221,18,8⟩
private def box80177a0 := curve80177a0.asBox
private theorem pass80177a0 : window curve80177a0 box80177a0 qs29 0 9=true := by decide +kernel
private theorem no80177a0 {u v:ℤ} : ¬ Parameters curve80177a0 u v := by
  apply misses (b:=box80177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80177a0
private def shape80177o0 : Shape 80177:=primeShape curve80177a0 (by
  constructor
  · change Nat.Prime 80177;norm_num
  · decide +kernel) no80177a0
theorem viaConic80177 : PowerfulEuclid.Cube.Primitive.SquareGoal 80177:=squareGoal (by decide +kernel) (clearNorm 80177 80177 (by norm_num) (by decide) (by decide) [shape80177o0] (by decide +kernel))
private def curve80209a0 : Chart := ⟨80209,21034052,8578575,143659281820009626,28809547496896301,587905756414265699180,-20729217861975275,-4157053961304899,3614405,-306615250355322535888129177,-2329537,197618023012636103116619410,278138,16,12⟩
private def box80209a0 := curve80209a0.asBox
private theorem pass80209a0 : window curve80209a0 box80209a0 qs29 0 13=true := by decide +kernel
private theorem no80209a0 {u v:ℤ} : ¬ Parameters curve80209a0 u v := by
  apply misses (b:=box80209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80209a0
private def shape80209o0 : Shape 80209:=primeShape curve80209a0 (by
  constructor
  · change Nat.Prime 80209;norm_num
  · decide +kernel) no80209a0
theorem viaConic80209 : PowerfulEuclid.Cube.Primitive.SquareGoal 80209:=squareGoal (by decide +kernel) (clearNorm 80209 80209 (by norm_num) (by decide) (by decide) [shape80209o0] (by decide +kernel))
private def shape80257o0 : Shape 80257:=badShape 80257 17 6312537 21842668 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve80257a0 : Chart := ⟨80257,8481132,21095513,26510790854248591148535449985096356921,3396364801932267538264356177274027524,45431274701080002953419463495153581158774,6840063816177006928083682236266162486,876297961684951333998421685732968865,-8603460983863520,-100847604349363556308652686536266688021052878815869712911,-56823081766625391,-666065863338036896634474798687823871069793768076862785660,278013,100,3⟩
private def box80257a0 := curve80257a0.asBox
private theorem pass80257a0 : window curve80257a0 box80257a0 qs29 0 4=true := by decide +kernel
private theorem no80257a0 {u v:ℤ} : ¬ Parameters curve80257a0 u v := by
  apply misses (b:=box80257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80257a0
private def curve80257a1 : Chart := ⟨80257,8481132,21095513,59882488734855018273311685324563019046550865916453614601,7671697841321728444399966716017993198310092161738159956,102620016534056275950044344190064195016350818547696795416718,-26207726841805743330057198591025914329863131890781783000,-3357538500586792997522382342134333809286692030817202599,21961197155067884485689214,-986319463120296607583766376373344233579019341838988829765659921556000931959681140091,-88436629644871535310563607,3971858567435577141597769336320635683307641707557362462773345750939241317031720167674,278013,27,14⟩
private def box80257a1 := curve80257a1.asBox
private theorem pass80257a1 : window curve80257a1 box80257a1 qs29 0 15=true := by decide +kernel
private theorem no80257a1 {u v:ℤ} : ¬ Parameters curve80257a1 u v := by
  apply misses (b:=box80257a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80257a1
private def shape80257o1 : Shape 80257:=doubleShape curve80257a0 curve80257a1 17 4721 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no80257a0 no80257a1
theorem viaConic80257 : PowerfulEuclid.Cube.Primitive.SquareGoal 80257:=squareGoal (by decide +kernel) (clearNorm 80257 17 (by norm_num) (by decide) (by decide) [shape80257o0,shape80257o1] (by decide +kernel))
private def curve80273a0 : Chart := ⟨80273,22706791,1288856,120760089900043886204,964093634258025375,575162502678194195706109,22568780018790675749,180178875049660769,-133081226,-14305136745109316581587101687901,58936335,6335171058843208234897627534309,277972,11,10⟩
private def box80273a0 := curve80273a0.asBox
private theorem pass80273a0 : window curve80273a0 box80273a0 qs29 0 11=true := by decide +kernel
private theorem no80273a0 {u v:ℤ} : ¬ Parameters curve80273a0 u v := by
  apply misses (b:=box80273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80273a0
private def shape80273o0 : Shape 80273:=primeShape curve80273a0 (by
  constructor
  · change Nat.Prime 80273;norm_num
  · decide +kernel) no80273a0
theorem viaConic80273 : PowerfulEuclid.Cube.Primitive.SquareGoal 80273:=squareGoal (by decide +kernel) (clearNorm 80273 80273 (by norm_num) (by decide) (by decide) [shape80273o0] (by decide +kernel))
private def curve80369a0 : Chart := ⟨80369,21473503,7616180,457854694196584078559,17682299744337533851,2090807546738858411104660,-52641235739098533524,-2032998942785587397,-96616651,23225466349791684926009813840030,-363958851,87491275666441240392658112936881,277723,18,8⟩
private def box80369a0 := curve80369a0.asBox
private theorem pass80369a0 : window curve80369a0 box80369a0 qs29 0 9=true := by decide +kernel
private theorem no80369a0 {u v:ℤ} : ¬ Parameters curve80369a0 u v := by
  apply misses (b:=box80369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80369a0
private def shape80369o0 : Shape 80369:=primeShape curve80369a0 (by
  constructor
  · change Nat.Prime 80369;norm_num
  · decide +kernel) no80369a0
theorem viaConic80369 : PowerfulEuclid.Cube.Primitive.SquareGoal 80369:=squareGoal (by decide +kernel) (clearNorm 80369 80369 (by norm_num) (by decide) (by decide) [shape80369o0] (by decide +kernel))
private def curve80449a0 : Chart := ⟨80449,22049640,5872193,21183864629873,1356974704692,97553602624667232,-7468280780714,-478395622519,13677,-470380819384381618226,68140,-2343478031209458467933,277515,12,12⟩
private def box80449a0 := curve80449a0.asBox
private theorem pass80449a0 : window curve80449a0 box80449a0 qs29 0 13=true := by decide +kernel
private theorem no80449a0 {u v:ℤ} : ¬ Parameters curve80449a0 u v := by
  apply misses (b:=box80449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80449a0
private def shape80449o0 : Shape 80449:=primeShape curve80449a0 (by
  constructor
  · change Nat.Prime 80449;norm_num
  · decide +kernel) no80449a0
theorem viaConic80449 : PowerfulEuclid.Cube.Primitive.SquareGoal 80449:=squareGoal (by decide +kernel) (clearNorm 80449 80449 (by norm_num) (by decide) (by decide) [shape80449o0] (by decide +kernel))
private def curve80513a0 : Chart := ⟨80513,14244464,17860799,400656448640,1371330631,1505638599608876,71178626569,243623761,4267,1141355272995182708,8880,2375260094726323517,277350,19,10⟩
private def box80513a0 := curve80513a0.asBox
private theorem pass80513a0 : window curve80513a0 box80513a0 qs29 0 11=true := by decide +kernel
private theorem no80513a0 {u v:ℤ} : ¬ Parameters curve80513a0 u v := by
  apply misses (b:=box80513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80513a0
private def shape80513o0 : Shape 80513:=primeShape curve80513a0 (by
  constructor
  · change Nat.Prime 80513;norm_num
  · decide +kernel) no80513a0
theorem viaConic80513 : PowerfulEuclid.Cube.Primitive.SquareGoal 80513:=squareGoal (by decide +kernel) (clearNorm 80513 80513 (by norm_num) (by decide) (by decide) [shape80513o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,19,0,3,0,5,3,0,0,3,5,31,3,7,0,3,37,29,3,0,5,3,101,0,3,5,13,3,83,149,3,11]
private def accepted : List ℕ:=[80177,80209,80257,80273,80369,80449,80513]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5009+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5009 {b : ℕ} (lo : 80145≤b) (hi : b<80657) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5009,by omega⟩
  have eq : 16*(5009+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic80177
  · exact viaConic80209
  · exact viaConic80257
  · exact viaConic80273
  · exact viaConic80369
  · exact viaConic80449
  · exact viaConic80513
#print axioms conicRange5009
end PrimeQuartic191889.AllSmall
