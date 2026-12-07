import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve79633a0 : Chart := ⟨79633,22146641,3809484,4378752029201445,731206213882463,19707683134995354796,824266626578428,137643985142497,370165,1373245828215179920760286,-976706,-3623404265375536638218351,279645,18,8⟩
private def box79633a0 := curve79633a0.asBox
private theorem pass79633a0 : window curve79633a0 box79633a0 qs29 0 9=true := by decide +kernel
private theorem no79633a0 {u v:ℤ} : ¬ Parameters curve79633a0 u v := by
  apply misses (b:=box79633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79633a0
private def shape79633o0 : Shape 79633:=primeShape curve79633a0 (by
  constructor
  · change Nat.Prime 79633;norm_num
  · decide +kernel) no79633a0
theorem viaConic79633 : PowerfulEuclid.Cube.Primitive.SquareGoal 79633:=squareGoal (by decide +kernel) (clearNorm 79633 79633 (by norm_num) (by decide) (by decide) [shape79633o0] (by decide +kernel))
private def curve79697a0 : Chart := ⟨79697,21711193,5901568,7091187123400231,263768358977536,32682693383418528163,-918906241046592,-34180227800681,82208,-348164252001251442934621,-1264811,5356680319895324527899729,279477,13,12⟩
private def box79697a0 := curve79697a0.asBox
private theorem pass79697a0 : window curve79697a0 box79697a0 qs29 0 13=true := by decide +kernel
private theorem no79697a0 {u v:ℤ} : ¬ Parameters curve79697a0 u v := by
  apply misses (b:=box79697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79697a0
private def shape79697o0 : Shape 79697:=primeShape curve79697a0 (by
  constructor
  · change Nat.Prime 79697;norm_num
  · decide +kernel) no79697a0
theorem viaConic79697 : PowerfulEuclid.Cube.Primitive.SquareGoal 79697:=squareGoal (by decide +kernel) (clearNorm 79697 79697 (by norm_num) (by decide) (by decide) [shape79697o0] (by decide +kernel))
private def curve79777a0 : Chart := ⟨79777,20097207,10189828,34888241334302154243,2624509989258092767,149858675397200203646628,-10858632709954072366,-816853728563821147,13812581,-644247575774145736923497318609,-92874084,4331840911502663854009239224897,279267,15,12⟩
private def box79777a0 := curve79777a0.asBox
private theorem pass79777a0 : window curve79777a0 box79777a0 qs29 0 13=true := by decide +kernel
private theorem no79777a0 {u v:ℤ} : ¬ Parameters curve79777a0 u v := by
  apply misses (b:=box79777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79777a0
private def shape79777o0 : Shape 79777:=primeShape curve79777a0 (by
  constructor
  · change Nat.Prime 79777;norm_num
  · decide +kernel) no79777a0
theorem viaConic79777 : PowerfulEuclid.Cube.Primitive.SquareGoal 79777:=squareGoal (by decide +kernel) (clearNorm 79777 79777 (by norm_num) (by decide) (by decide) [shape79777o0] (by decide +kernel))
private def curve79841a0 : Chart := ⟨79841,14699311,17113840,1277044080825175,3074528393433,4882388787085073464,-304841812642597,-733917350660,233810,-272498482661753788275919,-505799,589493434976401370155988,279099,19,10⟩
private def box79841a0 := curve79841a0.asBox
private theorem pass79841a0 : window curve79841a0 box79841a0 qs29 0 11=true := by decide +kernel
private theorem no79841a0 {u v:ℤ} : ¬ Parameters curve79841a0 u v := by
  apply misses (b:=box79841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79841a0
private def shape79841o0 : Shape 79841:=primeShape curve79841a0 (by
  constructor
  · change Nat.Prime 79841;norm_num
  · decide +kernel) no79841a0
theorem viaConic79841 : PowerfulEuclid.Cube.Primitive.SquareGoal 79841:=squareGoal (by decide +kernel) (clearNorm 79841 79841 (by norm_num) (by decide) (by decide) [shape79841o0] (by decide +kernel))
private def curve79873a0 : Chart := ⟨79873,21386521,7223724,919967438118851,213097680417375,3781107621381838436,-285337834391367,-66094546529224,285049,-334291601200859347236926,-243471,285530945332116324320105,279015,18,10⟩
private def box79873a0 := curve79873a0.asBox
private theorem pass79873a0 : window curve79873a0 box79873a0 qs29 0 11=true := by decide +kernel
private theorem no79873a0 {u v:ℤ} : ¬ Parameters curve79873a0 u v := by
  apply misses (b:=box79873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79873a0
private def shape79873o0 : Shape 79873:=primeShape curve79873a0 (by
  constructor
  · change Nat.Prime 79873;norm_num
  · decide +kernel) no79873a0
theorem viaConic79873 : PowerfulEuclid.Cube.Primitive.SquareGoal 79873:=squareGoal (by decide +kernel) (clearNorm 79873 79873 (by norm_num) (by decide) (by decide) [shape79873o0] (by decide +kernel))
private def curve79889a0 : Chart := ⟨79889,21962720,5245063,3581471824018472862,86149790620483015,16682770842209489968250,-223559412179118967,-5377564726688192,-17532146,18257221438523664924712074399,9829581,-10236102127195660177271866033,278973,18,7⟩
private def box79889a0 := curve79889a0.asBox
private theorem pass79889a0 : window curve79889a0 box79889a0 qs29 0 8=true := by decide +kernel
private theorem no79889a0 {u v:ℤ} : ¬ Parameters curve79889a0 u v := by
  apply misses (b:=box79889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79889a0
private def shape79889o0 : Shape 79889:=primeShape curve79889a0 (by
  constructor
  · change Nat.Prime 79889;norm_num
  · decide +kernel) no79889a0
theorem viaConic79889 : PowerfulEuclid.Cube.Primitive.SquareGoal 79889:=squareGoal (by decide +kernel) (clearNorm 79889 79889 (by norm_num) (by decide) (by decide) [shape79889o0] (by decide +kernel))
private def curve80081a0 : Chart := ⟨80081,9574279,20539960,750858239048669511538373414757617313874731299707,157688670624682687217617902117039118461877354755,543925725718467037834385765909048141021290424543264,128086791273866131264396027038244664226783378166,26899665995737929650141184987669442095106927033,-3432254511474912211967,-318467765000824393991027331004591607255826276641660354018639545601284517,-312771563165051939549,-29021058998968217532484095305225116123625452463641175464950611005186702,278471,43,21⟩
private def box80081a0 := curve80081a0.asBox
private theorem pass80081a0 : window curve80081a0 box80081a0 qs29 0 22=true := by decide +kernel
private theorem no80081a0 {u v:ℤ} : ¬ Parameters curve80081a0 u v := by
  apply misses (b:=box80081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80081a0
private def curve80081a1 : Chart := ⟨80081,9574279,20539960,1931612920913039857612725897859982661152323646294480591888311581497252,405660426722030608345346392664297317399310289311065457718564597820815,1399270734707552271100393993417216887484742310100336124083663320712624579,-684067546901367411202951264328824263618258781025708377128476730497955,-143661874477176500575793900297304514010753697499027306696914481923787,51705264566784102703487033672561,-25622140088296690245957312500196348139866509775266637798099025817329085510449252699147654530950855606961,403876741983441044705271345155502,-200137965605775970138590825942094921708055220344640358211651998406979547924270107480334151204361572401343,278471,51,18⟩
private def box80081a1 := curve80081a1.asBox
private theorem pass80081a1 : window curve80081a1 box80081a1 qs29 0 19=true := by decide +kernel
private theorem no80081a1 {u v:ℤ} : ¬ Parameters curve80081a1 u v := by
  apply misses (b:=box80081a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80081a1
private def shape80081o0 : Shape 80081:=doubleShape curve80081a0 curve80081a1 73 1097 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no80081a0 no80081a1
private def curve80081a2 : Chart := ⟨80081,11898745,19286696,1713543581739251075533054058407446409,483648844003032257405235623937440448,431663263915876671068690505209194474339,167278324904568454985119258195507965,47214421231551310532878291433422969,923382562779703,38910899953404249687467628798286582449335132943716239,7780803547952896,327879343421951533356978195889452774381148476709614215,278471,112,25⟩
private def box80081a2 := curve80081a2.asBox
private theorem pass80081a2 : window curve80081a2 box80081a2 qs29 0 26=true := by decide +kernel
private theorem no80081a2 {u v:ℤ} : ¬ Parameters curve80081a2 u v := by
  apply misses (b:=box80081a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80081a2
private def curve80081a3 : Chart := ⟨80081,11898745,19286696,5932647510676101511265559754374359086647639950104397857,1674493803947245005829723681093564146160484355982734144,1494508815190528766901449014345489869693088731494665982443,848119122667194474043136540033639002864515533160000925,239382200503185451168998296364252706346791358641922593,1105953883461471540207027,236289165752310211475142705709277161432708114045016331441594499899468254696673448,-13940696086689885002970544,-2978456423536039693237014220847236865816539026192641998722657680019340317284498693,278471,94,30⟩
private def box80081a3 := curve80081a3.asBox
private theorem pass80081a3 : window curve80081a3 box80081a3 qs29 0 31=true := by decide +kernel
private theorem no80081a3 {u v:ℤ} : ¬ Parameters curve80081a3 u v := by
  apply misses (b:=box80081a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80081a3
private def shape80081o1 : Shape 80081:=doubleShape curve80081a2 curve80081a3 73 1097 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no80081a2 no80081a3
theorem viaConic80081 : PowerfulEuclid.Cube.Primitive.SquareGoal 80081:=squareGoal (by decide +kernel) (clearNorm 80081 73 (by norm_num) (by decide) (by decide) [shape80081o0,shape80081o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,23,3,7,0,3,13,5,3,0,7,3,5,0,3,0,0,3,229,11,3,211,5,3,7,163,3,5,0,3,11,7]
private def accepted : List ℕ:=[79633,79697,79777,79841,79873,79889,80081]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4977+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4977 {b : ℕ} (lo : 79633≤b) (hi : b<80145) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4977,by omega⟩
  have eq : 16*(4977+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic79633
  · exact viaConic79697
  · exact viaConic79777
  · exact viaConic79841
  · exact viaConic79873
  · exact viaConic79889
  · exact viaConic80081
#print axioms conicRange4977
end PrimeQuartic191889.AllSmall
