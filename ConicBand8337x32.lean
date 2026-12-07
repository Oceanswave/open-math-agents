import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve133537a0 : Chart := ⟨133537,48396023,6250932,487554303894352562587802125684253745697479,254310430755910331793513188595485773586837,2612301181680511309739939212308718436570239828,-205519965796435175380432212420291619341236,-107200101841284952544191498052810446353189,-6921509377026419981,7621756730138382656039819624917426919709030231496828396147396827,2139764372738578399,-2356243793147481681749297724172151581106123479009494519102281054,189769,10,10⟩
private def box133537a0 := curve133537a0.asBox
private theorem pass133537a0 : window curve133537a0 box133537a0 qs29 0 11=true := by decide +kernel
private theorem no133537a0 {u v:ℤ} : ¬ Parameters curve133537a0 u v := by
  apply misses (b:=box133537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133537a0
private def curve133537a1 : Chart := ⟨133537,48396023,6250932,1339865019477105946363372728781672674829986625919665235349344,698879381297195156908380451391861945682323926657151299262941,7178956160853844995368844565439025163206934631345445826763165847,43705676044502605109981466175508972606526843832479212198667,22797069398138385902941303554853585179065542588332719115092,2383575407737036971327667268,558170642558696084306864186283206944840584875170281016295109199324741465672754831768989899,13271518048912732337049823717,3107840319649832316262002930382455006309040942748652817350058316243137667398902361127248838,189769,13,8⟩
private def box133537a1 := curve133537a1.asBox
private theorem pass133537a1 : window curve133537a1 box133537a1 qs29 0 9=true := by decide +kernel
private theorem no133537a1 {u v:ℤ} : ¬ Parameters curve133537a1 u v := by
  apply misses (b:=box133537a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133537a1
private def shape133537o0 : Shape 133537:=doubleShape curve133537a0 curve133537a1 41 3257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no133537a0 no133537a1
private def curve133537a2 : Chart := ⟨133537,24899913,41967172,36506415721476946836006239037019392389404028047,827718452755496422159385726635604608442547468,175017900912209879172965798426986381025578639147659,11627308195465303778272774167781931109041546833,263628662498353834149641139394226105503697635,-1285090865730444868079,-71635170106894813870495334058168369104431959708505434134657909137329353,1001107653545376669697,55805016570773685151559004736602910233421126525395256024448933031544760,189769,10,10⟩
private def box133537a2 := curve133537a2.asBox
private theorem pass133537a2 : window curve133537a2 box133537a2 qs29 0 11=true := by decide +kernel
private theorem no133537a2 {u v:ℤ} : ¬ Parameters curve133537a2 u v := by
  apply misses (b:=box133537a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133537a2
private def curve133537a3 : Chart := ⟨133537,24899913,41967172,90093025081169315579355892967083809581034828748676105448904000343,2042700107648805428273756506554741767817852022130318419257327668,431921124682256886011523861851856652742065354511849023955642562554963,-42549245725190154102008877454570730214748070425777568841783118852,-964728942611428731398595449030941657729412172602232266955311945,-2388132245482867737846573678140,487150905450286003190719051886952220698842628732092451218773223324155117702329359097039283724305219,2698217190800826880408156193579,-550404589229260754453674920467820356056434399949823617499853622632864648841682585498320424449215920,189769,11,10⟩
private def box133537a3 := curve133537a3.asBox
private theorem pass133537a3 : window curve133537a3 box133537a3 qs29 0 11=true := by decide +kernel
private theorem no133537a3 {u v:ℤ} : ¬ Parameters curve133537a3 u v := by
  apply misses (b:=box133537a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133537a3
private def shape133537o1 : Shape 133537:=doubleShape curve133537a2 curve133537a3 41 3257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no133537a2 no133537a3
theorem viaConic133537 : PowerfulEuclid.Cube.Primitive.SquareGoal 133537:=squareGoal (by decide +kernel) (clearNorm 133537 41 (by norm_num) (by decide) (by decide) [shape133537o0,shape133537o1] (by decide +kernel))
private def curve133633a0 : Chart := ⟨133633,47011239,13279004,3727216819044,4451411125,25546925325659823,269685558719,322085179,-1319,-2438127809560859506,64296,118849026264992435783,189667,23,2⟩
private def box133633a0 := curve133633a0.asBox
private theorem pass133633a0 : window curve133633a0 box133633a0 qs29 0 3=true := by decide +kernel
private theorem no133633a0 {u v:ℤ} : ¬ Parameters curve133633a0 u v := by
  apply misses (b:=box133633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133633a0
private def shape133633o0 : Shape 133633:=primeShape curve133633a0 (by
  constructor
  · change Nat.Prime 133633;norm_num
  · decide +kernel) no133633a0
theorem viaConic133633 : PowerfulEuclid.Cube.Primitive.SquareGoal 133633:=squareGoal (by decide +kernel) (clearNorm 133633 133633 (by norm_num) (by decide) (by decide) [shape133633o0] (by decide +kernel))
private def curve133649a0 : Chart := ⟨133649,35145007,33942220,1148578045916501842461881,761134408852773062709,6804780291897228820731508060,152312640166893881906168,100933838798675507873,-7306219044,-6592987180959846634629691991358127231,11409613841,10295809274318143181542998323246896188,189650,11,8⟩
private def box133649a0 := curve133649a0.asBox
private theorem pass133649a0 : window curve133649a0 box133649a0 qs29 0 9=true := by decide +kernel
private theorem no133649a0 {u v:ℤ} : ¬ Parameters curve133649a0 u v := by
  apply misses (b:=box133649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133649a0
private def shape133649o0 : Shape 133649:=primeShape curve133649a0 (by
  constructor
  · change Nat.Prime 133649;norm_num
  · decide +kernel) no133649a0
theorem viaConic133649 : PowerfulEuclid.Cube.Primitive.SquareGoal 133649:=squareGoal (by decide +kernel) (clearNorm 133649 133649 (by norm_num) (by decide) (by decide) [shape133649o0] (by decide +kernel))
private def curve133697a0 : Chart := ⟨133697,44886688,19365023,2076549492548378969,305476948912464,13911485210198278707928,408950620918479883,60159889461977,-6403505,-17543645242542423551641634149,21067624,57718846406658944349185411895,189599,15,4⟩
private def box133697a0 := curve133697a0.asBox
private theorem pass133697a0 : window curve133697a0 box133697a0 qs29 0 5=true := by decide +kernel
private theorem no133697a0 {u v:ℤ} : ¬ Parameters curve133697a0 u v := by
  apply misses (b:=box133697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133697a0
private def shape133697o0 : Shape 133697:=primeShape curve133697a0 (by
  constructor
  · change Nat.Prime 133697;norm_num
  · decide +kernel) no133697a0
theorem viaConic133697 : PowerfulEuclid.Cube.Primitive.SquareGoal 133697:=squareGoal (by decide +kernel) (clearNorm 133697 133697 (by norm_num) (by decide) (by decide) [shape133697o0] (by decide +kernel))
private def shape133841o0 : Shape 133841:=badShape 133841 17 10344089 47859680 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape133841o1 : Shape 133841:=badShape 133841 17 15113464 46573945 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic133841 : PowerfulEuclid.Cube.Primitive.SquareGoal 133841:=squareGoal (by decide +kernel) (clearNorm 133841 17 (by norm_num) (by decide) (by decide) [shape133841o0,shape133841o1] (by decide +kernel))
private def curve133873a0 : Chart := ⟨133873,39611359,28813356,92184911946980,7553764020061,542431070119204299,8713066094879,713961143769,31750,1627794027210285929051,-148951,-7636584193606277147026,189412,15,6⟩
private def box133873a0 := curve133873a0.asBox
private theorem pass133873a0 : window curve133873a0 box133873a0 qs29 0 7=true := by decide +kernel
private theorem no133873a0 {u v:ℤ} : ¬ Parameters curve133873a0 u v := by
  apply misses (b:=box133873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133873a0
private def shape133873o0 : Shape 133873:=primeShape curve133873a0 (by
  constructor
  · change Nat.Prime 133873;norm_num
  · decide +kernel) no133873a0
theorem viaConic133873 : PowerfulEuclid.Cube.Primitive.SquareGoal 133873:=squareGoal (by decide +kernel) (clearNorm 133873 133873 (by norm_num) (by decide) (by decide) [shape133873o0] (by decide +kernel))
private def ws : Array ℕ:=#[13,71,3,7,317,3,131,5,3,0,7,3,5,13,3,0,0,3,37,0,3,173,5,3,7,11,3,5,0,3,0,7]
private def accepted : List ℕ:=[133537,133633,133649,133697,133841,133873]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8337+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8337 {b : ℕ} (lo : 133393≤b) (hi : b<133905) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8337,by omega⟩
  have eq : 16*(8337+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic133537
  · exact viaConic133633
  · exact viaConic133649
  · exact viaConic133697
  · exact viaConic133841
  · exact viaConic133873
#print axioms conicRange8337
end PrimeQuartic191889.AllSmall
