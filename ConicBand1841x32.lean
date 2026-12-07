import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve29473a0 : Chart := ⟨29473,118844,5058441,654777,2750,180927076,229291,963,3,190072117,7,443501606,589332,91,48⟩
private def box29473a0 := curve29473a0.asBox
private theorem pass29473a0 : window curve29473a0 box29473a0 qs29 0 49=true := by decide +kernel
private theorem no29473a0 {u v:ℤ} : ¬ Parameters curve29473a0 u v := by
  apply misses (b:=box29473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤48 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29473a0
private def shape29473o0 : Shape 29473:=primeShape curve29473a0 (by
  constructor
  · change Nat.Prime 29473;norm_num
  · decide +kernel) no29473a0
theorem viaConic29473 : PowerfulEuclid.Cube.Primitive.SquareGoal 29473:=squareGoal (by decide +kernel) (clearNorm 29473 29473 (by norm_num) (by decide) (by decide) [shape29473o0] (by decide +kernel))
private def curve29537a0 : Chart := ⟨29537,3804073,3361268,13501823705158979,57279109126239,26234864680645005112,-3528974970282364,-14971054787905,-69045,473442463284345500777456,-2280026,15634167945432010062359619,588374,29,29⟩
private def box29537a0 := curve29537a0.asBox
private theorem pass29537a0 : window curve29537a0 box29537a0 qs29 0 30=true := by decide +kernel
private theorem no29537a0 {u v:ℤ} : ¬ Parameters curve29537a0 u v := by
  apply misses (b:=box29537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29537a0
private def shape29537o0 : Shape 29537:=primeShape curve29537a0 (by
  constructor
  · change Nat.Prime 29537;norm_num
  · decide +kernel) no29537a0
theorem viaConic29537 : PowerfulEuclid.Cube.Primitive.SquareGoal 29537:=squareGoal (by decide +kernel) (clearNorm 29537 29537 (by norm_num) (by decide) (by decide) [shape29537o0] (by decide +kernel))
private def curve29569a0 : Chart := ⟨29569,4588353,2190880,12291008802286597,49526044500933,26276964949829147400,-4257375151572736,-17154893841971,-603646,5494294322033873232390985,-2746867,25001566748528474079573339,587896,37,19⟩
private def box29569a0 := curve29569a0.asBox
private theorem pass29569a0 : window curve29569a0 box29569a0 qs29 0 20=true := by decide +kernel
private theorem no29569a0 {u v:ℤ} : ¬ Parameters curve29569a0 u v := by
  apply misses (b:=box29569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29569a0
private def shape29569o0 : Shape 29569:=primeShape curve29569a0 (by
  constructor
  · change Nat.Prime 29569;norm_num
  · decide +kernel) no29569a0
theorem viaConic29569 : PowerfulEuclid.Cube.Primitive.SquareGoal 29569:=squareGoal (by decide +kernel) (clearNorm 29569 29569 (by norm_num) (by decide) (by decide) [shape29569o0] (by decide +kernel))
private def curve29633a0 : Chart := ⟨29633,5063164,620921,12088974095,2988324388,25492557529042,-5540469702,-1369572025,1982,-23156568097948901,279,-3259678354857590,586943,30,24⟩
private def box29633a0 := curve29633a0.asBox
private theorem pass29633a0 : window curve29633a0 box29633a0 qs29 0 25=true := by decide +kernel
private theorem no29633a0 {u v:ℤ} : ¬ Parameters curve29633a0 u v := by
  apply misses (b:=box29633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29633a0
private def shape29633o0 : Shape 29633:=primeShape curve29633a0 (by
  constructor
  · change Nat.Prime 29633;norm_num
  · decide +kernel) no29633a0
theorem viaConic29633 : PowerfulEuclid.Cube.Primitive.SquareGoal 29633:=squareGoal (by decide +kernel) (clearNorm 29633 29633 (by norm_num) (by decide) (by decide) [shape29633o0] (by decide +kernel))
private def curve29761a0 : Chart := ⟨29761,5052385,912816,856659355811815,444334223307312,1419629736894249335,162019389691182,84036623414839,-81937,-21999559064803641549287,672760,180631745810040615212887,585049,47,24⟩
private def box29761a0 := curve29761a0.asBox
private theorem pass29761a0 : window curve29761a0 box29761a0 qs29 0 25=true := by decide +kernel
private theorem no29761a0 {u v:ℤ} : ¬ Parameters curve29761a0 u v := by
  apply misses (b:=box29761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29761a0
private def shape29761o0 : Shape 29761:=primeShape curve29761a0 (by
  constructor
  · change Nat.Prime 29761;norm_num
  · decide +kernel) no29761a0
theorem viaConic29761 : PowerfulEuclid.Cube.Primitive.SquareGoal 29761:=squareGoal (by decide +kernel) (clearNorm 29761 29761 (by norm_num) (by decide) (by decide) [shape29761o0] (by decide +kernel))
private def shape29857o0 : Shape 29857:=badShape 29857 73 246583 5153148 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve29857a0 : Chart := ⟨29857,4169737,3037932,1982866788907402877447245159816431572893,688510387337863044681474969304226169576,2474437502785470932373984294930621664434007,-533745037000225343785935500570594778356,-185332168666348276488658676416474470635,-281530648855374698,187517792378406948243910706033533211729891385597464431982803,-791707995988707501,527329213425712100457179577935723115465590130443300631925148,583638,67,20⟩
private def box29857a0 := curve29857a0.asBox
private theorem pass29857a0 : window curve29857a0 box29857a0 qs29 0 21=true := by decide +kernel
private theorem no29857a0 {u v:ℤ} : ¬ Parameters curve29857a0 u v := by
  apply misses (b:=box29857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29857a0
private def curve29857a1 : Chart := ⟨29857,4169737,3037932,100307904277658587273855940211474413612041214972530175551621,34829890950624187822748592660902737530599438710280012057496,125175146186810909742811114475794252136760753110335050160491599,-19020269461949606157625962761121509728582030709581806071098,-6604403870082089733388575478259497591104436494242001652067,-2615040083227396939722655551,62069459827882329303519857422842625221295673683155205981237124501109609945781309168661546,2987716591989734200249981861,-70915148174223384997250990419290073450144369647738534581170888564884192258375476429715757,583638,60,22⟩
private def box29857a1 := curve29857a1.asBox
private theorem pass29857a1 : window curve29857a1 box29857a1 qs29 0 23=true := by decide +kernel
private theorem no29857a1 {u v:ℤ} : ¬ Parameters curve29857a1 u v := by
  apply misses (b:=box29857a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29857a1
private def shape29857o1 : Shape 29857:=doubleShape curve29857a0 curve29857a1 73 409 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no29857a0 no29857a1
theorem viaConic29857 : PowerfulEuclid.Cube.Primitive.SquareGoal 29857:=squareGoal (by decide +kernel) (clearNorm 29857 73 (by norm_num) (by decide) (by decide) [shape29857o0,shape29857o1] (by decide +kernel))
private def curve29873a0 : Chart := ⟨29873,4939324,1503871,179080372555,933342262,397361304816332,-76750952648,-400015405,5368,-914184525711815463,-1487,253240012990586735,583403,41,15⟩
private def box29873a0 := curve29873a0.asBox
private theorem pass29873a0 : window curve29873a0 box29873a0 qs29 0 16=true := by decide +kernel
private theorem no29873a0 {u v:ℤ} : ¬ Parameters curve29873a0 u v := by
  apply misses (b:=box29873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29873a0
private def shape29873o0 : Shape 29873:=primeShape curve29873a0 (by
  constructor
  · change Nat.Prime 29873;norm_num
  · decide +kernel) no29873a0
theorem viaConic29873 : PowerfulEuclid.Cube.Primitive.SquareGoal 29873:=squareGoal (by decide +kernel) (clearNorm 29873 29873 (by norm_num) (by decide) (by decide) [shape29873o0] (by decide +kernel))
private def curve29921a0 : Chart := ⟨29921,2922644,4271465,966581740281001,1927104018266,1647617916294371780,-112519172770881,-224332967345,457820,-87809036314990064790337,190093,-36459488751529872845637,582701,31,31⟩
private def box29921a0 := curve29921a0.asBox
private theorem pass29921a0 : window curve29921a0 box29921a0 qs29 0 32=true := by decide +kernel
private theorem no29921a0 {u v:ℤ} : ¬ Parameters curve29921a0 u v := by
  apply misses (b:=box29921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29921a0
private def shape29921o0 : Shape 29921:=primeShape curve29921a0 (by
  constructor
  · change Nat.Prime 29921;norm_num
  · decide +kernel) no29921a0
theorem viaConic29921 : PowerfulEuclid.Cube.Primitive.SquareGoal 29921:=squareGoal (by decide +kernel) (clearNorm 29921 29921 (by norm_num) (by decide) (by decide) [shape29921o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,37,3,53,0,3,0,5,3,7,0,3,5,67,3,43,7,3,0,11,3,13,5,3,0,0,3,5,0,3,7]
private def accepted : List ℕ:=[29473,29537,29569,29633,29761,29857,29873,29921]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1841+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1841 {b : ℕ} (lo : 29457≤b) (hi : b<29969) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1841,by omega⟩
  have eq : 16*(1841+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic29473
  · exact viaConic29537
  · exact viaConic29569
  · exact viaConic29633
  · exact viaConic29761
  · exact viaConic29857
  · exact viaConic29873
  · exact viaConic29921
#print axioms conicRange1841
end PrimeQuartic191889.AllSmall
