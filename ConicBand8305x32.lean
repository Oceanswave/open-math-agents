import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve132929a0 : Chart := ⟨132929,34455265,34083808,2626134223,129431952,14624491388767,-668814114,-32963249,-129,480461941096820,-746,2778485333784711,190420,15,6⟩
private def box132929a0 := curve132929a0.asBox
private theorem pass132929a0 : window curve132929a0 box132929a0 qs29 0 7=true := by decide +kernel
private theorem no132929a0 {u v:ℤ} : ¬ Parameters curve132929a0 u v := by
  apply misses (b:=box132929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132929a0
private def shape132929o0 : Shape 132929:=primeShape curve132929a0 (by
  constructor
  · change Nat.Prime 132929;norm_num
  · decide +kernel) no132929a0
theorem viaConic132929 : PowerfulEuclid.Cube.Primitive.SquareGoal 132929:=squareGoal (by decide +kernel) (clearNorm 132929 132929 (by norm_num) (by decide) (by decide) [shape132929o0] (by decide +kernel))
private def curve132961a0 : Chart := ⟨132961,45495216,16755695,335,16,2216852,-21,-1,0,1,1,-138975,190386,40,1⟩
private def box132961a0 := curve132961a0.asBox
private theorem pass132961a0 : window curve132961a0 box132961a0 qs29 0 2=true := by decide +kernel
private theorem no132961a0 {u v:ℤ} : ¬ Parameters curve132961a0 u v := by
  apply misses (b:=box132961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132961a0
private def shape132961o0 : Shape 132961:=primeShape curve132961a0 (by
  constructor
  · change Nat.Prime 132961;norm_num
  · decide +kernel) no132961a0
theorem viaConic132961 : PowerfulEuclid.Cube.Primitive.SquareGoal 132961:=squareGoal (by decide +kernel) (clearNorm 132961 132961 (by norm_num) (by decide) (by decide) [shape132961o0] (by decide +kernel))
private def curve133073a0 : Chart := ⟨133073,35023601,33613396,1947325942431433,26305351024000,11372963742249704417,791728757872183,10695026671097,-202771,-937599286138980503753945,424336,1962100747557936938915989,190265,21,4⟩
private def box133073a0 := curve133073a0.asBox
private theorem pass133073a0 : window curve133073a0 box133073a0 qs29 0 5=true := by decide +kernel
private theorem no133073a0 {u v:ℤ} : ¬ Parameters curve133073a0 u v := by
  apply misses (b:=box133073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133073a0
private def shape133073o0 : Shape 133073:=primeShape curve133073a0 (by
  constructor
  · change Nat.Prime 133073;norm_num
  · decide +kernel) no133073a0
theorem viaConic133073 : PowerfulEuclid.Cube.Primitive.SquareGoal 133073:=squareGoal (by decide +kernel) (clearNorm 133073 133073 (by norm_num) (by decide) (by decide) [shape133073o0] (by decide +kernel))
private def curve133121a0 : Chart := ⟨133121,47546044,9921575,710705635255,231842412,4900240151598442,-352877509973,-115113725,4901,-11924393201180316133,7602,-18496069601177874565,190214,9,7⟩
private def box133121a0 := curve133121a0.asBox
private theorem pass133121a0 : window curve133121a0 box133121a0 qs29 0 8=true := by decide +kernel
private theorem no133121a0 {u v:ℤ} : ¬ Parameters curve133121a0 u v := by
  apply misses (b:=box133121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133121a0
private def shape133121o0 : Shape 133121:=primeShape curve133121a0 (by
  constructor
  · change Nat.Prime 133121;norm_num
  · decide +kernel) no133121a0
theorem viaConic133121 : PowerfulEuclid.Cube.Primitive.SquareGoal 133121:=squareGoal (by decide +kernel) (clearNorm 133121 133121 (by norm_num) (by decide) (by decide) [shape133121o0] (by decide +kernel))
private def curve133153a0 : Chart := ⟨133153,13847031,46572796,136338512,10793861,344533221937,-24743245,-1958912,-10,625272331051,-119,7440740739507,190180,19,9⟩
private def box133153a0 := curve133153a0.asBox
private theorem pass133153a0 : window curve133153a0 box133153a0 qs29 0 10=true := by decide +kernel
private theorem no133153a0 {u v:ℤ} : ¬ Parameters curve133153a0 u v := by
  apply misses (b:=box133153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133153a0
private def shape133153o0 : Shape 133153:=primeShape curve133153a0 (by
  constructor
  · change Nat.Prime 133153;norm_num
  · decide +kernel) no133153a0
theorem viaConic133153 : PowerfulEuclid.Cube.Primitive.SquareGoal 133153:=squareGoal (by decide +kernel) (clearNorm 133153 133153 (by norm_num) (by decide) (by decide) [shape133153o0] (by decide +kernel))
private def curve133169a0 : Chart := ⟨133169,18457153,44954980,3810924667832279,81776413890864,15489113453594475145,811630128078414,17416298422343,-54788,-180733976428828966638979,-670183,-2210791387256367878897037,190163,13,8⟩
private def box133169a0 := curve133169a0.asBox
private theorem pass133169a0 : window curve133169a0 box133169a0 qs29 0 9=true := by decide +kernel
private theorem no133169a0 {u v:ℤ} : ¬ Parameters curve133169a0 u v := by
  apply misses (b:=box133169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133169a0
private def shape133169o0 : Shape 133169:=primeShape curve133169a0 (by
  constructor
  · change Nat.Prime 133169;norm_num
  · decide +kernel) no133169a0
theorem viaConic133169 : PowerfulEuclid.Cube.Primitive.SquareGoal 133169:=squareGoal (by decide +kernel) (clearNorm 133169 133169 (by norm_num) (by decide) (by decide) [shape133169o0] (by decide +kernel))
private def curve133201a0 : Chart := ⟨133201,35960300,32713551,3159,100,18380150,1232,39,0,1,1,7168198,190128,15,5⟩
private def box133201a0 := curve133201a0.asBox
private theorem pass133201a0 : window curve133201a0 box133201a0 qs29 0 6=true := by decide +kernel
private theorem no133201a0 {u v:ℤ} : ¬ Parameters curve133201a0 u v := by
  apply misses (b:=box133201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133201a0
private def shape133201o0 : Shape 133201:=primeShape curve133201a0 (by
  constructor
  · change Nat.Prime 133201;norm_num
  · decide +kernel) no133201a0
theorem viaConic133201 : PowerfulEuclid.Cube.Primitive.SquareGoal 133201:=squareGoal (by decide +kernel) (clearNorm 133201 133201 (by norm_num) (by decide) (by decide) [shape133201o0] (by decide +kernel))
private def curve133297a0 : Chart := ⟨133297,40966273,26271612,5036555418671220775666293715285793,1075241001554038200309096494454627,26594655110475082556749619134427483036,2286542729567628522290612542734576,488148007966333891687616155545521,-293155208912948,-3539465492365757809282543371746200203136934142829531,644688636695847,7783771577406520322125126919847312872988381546152947,190026,12,8⟩
private def box133297a0 := curve133297a0.asBox
private theorem pass133297a0 : window curve133297a0 box133297a0 qs29 0 9=true := by decide +kernel
private theorem no133297a0 {u v:ℤ} : ¬ Parameters curve133297a0 u v := by
  apply misses (b:=box133297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133297a0
private def curve133297a1 : Chart := ⟨133297,40966273,26271612,1096797099404266377696149392648829543790557461,234127134774009507846749720106027726650058993,5791613482655242021917216169598861349379207319552,-292773710171845290861681185046492548960807899,-62496764385064333768573403735337775503692546,-60099121353548261018,92912356754753562919447677011167935062558211187956496512961901363577,-17009716865797787075,26296771835234905893250547330927846499000611772376134983771101410793,190026,58,1⟩
private def box133297a1 := curve133297a1.asBox
private theorem pass133297a1 : window curve133297a1 box133297a1 qs29 0 2=true := by decide +kernel
private theorem no133297a1 {u v:ℤ} : ¬ Parameters curve133297a1 u v := by
  apply misses (b:=box133297a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133297a1
private def shape133297o0 : Shape 133297:=doubleShape curve133297a0 curve133297a1 17 7841 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no133297a0 no133297a1
private def curve133297a2 : Chart := ⟨133297,30265407,38110868,54287365746595164046151982529091981245144,7379933803492212842789474036899847333109,238767900336282007008096198294840573105269973,26717712106683155139659940680873959662043,3632059578069520289675503515613086479977,800201117584983867,94031982264155766679516343154827185318690623744288489064028986,2180963000914962736,256285913271091558005940247161488948919324531638951618043111085,190026,14,8⟩
private def box133297a2 := curve133297a2.asBox
private theorem pass133297a2 : window curve133297a2 box133297a2 qs29 0 9=true := by decide +kernel
private theorem no133297a2 {u v:ℤ} : ¬ Parameters curve133297a2 u v := by
  apply misses (b:=box133297a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133297a2
private def curve133297a3 : Chart := ⟨133297,30265407,38110868,10567490881757235273977218693958460856781505116525593593091,1436565987053353851267930198195899474152748287041255693633,46478173606939546396706848476935882634816906863644352097268944,-2109349212178040470454298659879081545154778668271806583942,-286749178867412967231534141394448602977973278777722114135,-274455907083184804428544041,2546233569708122156779146541943730278079117295065134916557723955395541518481160488063823,495360402317262546566448347,-4595649985780946283063869147442465562436812285391269696636409739409486708984271661262502,190026,38,3⟩
private def box133297a3 := curve133297a3.asBox
private theorem pass133297a3 : window curve133297a3 box133297a3 qs29 0 4=true := by decide +kernel
private theorem no133297a3 {u v:ℤ} : ¬ Parameters curve133297a3 u v := by
  apply misses (b:=box133297a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass133297a3
private def shape133297o1 : Shape 133297:=doubleShape curve133297a2 curve133297a3 17 7841 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no133297a2 no133297a3
theorem viaConic133297 : PowerfulEuclid.Cube.Primitive.SquareGoal 133297:=squareGoal (by decide +kernel) (clearNorm 133297 17 (by norm_num) (by decide) (by decide) [shape133297o0,shape133297o1] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,11,0,3,0,13,3,23,5,3,19,0,3,5,0,3,0,0,3,0,7,3,227,5,3,0,29,3,5,19,3]
private def accepted : List ℕ:=[132929,132961,133073,133121,133153,133169,133201,133297]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8305+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8305 {b : ℕ} (lo : 132881≤b) (hi : b<133393) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8305,by omega⟩
  have eq : 16*(8305+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic132929
  · exact viaConic132961
  · exact viaConic133073
  · exact viaConic133121
  · exact viaConic133153
  · exact viaConic133169
  · exact viaConic133201
  · exact viaConic133297
#print axioms conicRange8305
end PrimeQuartic191889.AllSmall
