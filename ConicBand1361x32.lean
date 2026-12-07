import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve21809a0 : Chart := ⟨21809,2707585,1744148,914307879438532306933890156798407,368734366163170390854687933709620,848092071405387880757545795389982945,356837939780536196667993131781822,143910398791213107932222735804063,238328718855925,78885638005198420796790474065964442787977633118907,202496503825468,67025350426822976496140169238422436685938342049447,738671,103,23⟩
private def box21809a0 := curve21809a0.asBox
private theorem pass21809a0 : window curve21809a0 box21809a0 qs29 0 24=true := by decide +kernel
private theorem no21809a0 {u v:ℤ} : ¬ Parameters curve21809a0 u v := by
  apply misses (b:=box21809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21809a0
private def curve21809a1 : Chart := ⟨21809,2707585,1744148,115253234478792389176869897160882057685123132612685559,46480872930779348627290025805759429695373350382405396,106906389590905047563469574638805376257504988979035312591,-15323403316103036594385651395350859089223644894359098,-6179827972931445378866298369223575167928105328633073,2516444123296561227733118,-35767868862873905546277583370028889490427721542990939708726170644268134260847499,-7581728906177454363673599,107764079782055608359976450807704130989974410284255174072052977038853851357748550,738671,86,28⟩
private def box21809a1 := curve21809a1.asBox
private theorem pass21809a1 : window curve21809a1 box21809a1 qs29 0 29=true := by decide +kernel
private theorem no21809a1 {u v:ℤ} : ¬ Parameters curve21809a1 u v := by
  apply misses (b:=box21809a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21809a1
private def shape21809o0 : Shape 21809:=doubleShape curve21809a0 curve21809a1 113 193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no21809a0 no21809a1
private def shape21809o1 : Shape 21809:=badShape 21809 113 1816220 2659777 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic21809 : PowerfulEuclid.Cube.Primitive.SquareGoal 21809:=squareGoal (by decide +kernel) (clearNorm 21809 113 (by norm_num) (by decide) (by decide) [shape21809o0,shape21809o1] (by decide +kernel))
private def curve21841a0 : Chart := ⟨21841,2249415,2314936,8552237,138411,12609533496,-1450181,-23470,7,-14967164879,-122,260856302177,737860,75,18⟩
private def box21841a0 := curve21841a0.asBox
private theorem pass21841a0 : window curve21841a0 box21841a0 qs29 0 19=true := by decide +kernel
private theorem no21841a0 {u v:ℤ} : ¬ Parameters curve21841a0 u v := by
  apply misses (b:=box21841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21841a0
private def shape21841o0 : Shape 21841:=primeShape curve21841a0 (by
  constructor
  · change Nat.Prime 21841;norm_num
  · decide +kernel) no21841a0
theorem viaConic21841 : PowerfulEuclid.Cube.Primitive.SquareGoal 21841:=squareGoal (by decide +kernel) (clearNorm 21841 21841 (by norm_num) (by decide) (by decide) [shape21841o0] (by decide +kernel))
private def curve21937a0 : Chart := ⟨21937,3204927,534068,45224908,3204927,79795204137,-145231,-10292,-3,768740356,-593,151954343703,735436,120,8⟩
private def box21937a0 := curve21937a0.asBox
private theorem pass21937a0 : window curve21937a0 box21937a0 qs29 0 9=true := by decide +kernel
private theorem no21937a0 {u v:ℤ} : ¬ Parameters curve21937a0 u v := by
  apply misses (b:=box21937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21937a0
private def shape21937o0 : Shape 21937:=primeShape curve21937a0 (by
  constructor
  · change Nat.Prime 21937;norm_num
  · decide +kernel) no21937a0
theorem viaConic21937 : PowerfulEuclid.Cube.Primitive.SquareGoal 21937:=squareGoal (by decide +kernel) (clearNorm 21937 21937 (by norm_num) (by decide) (by decide) [shape21937o0] (by decide +kernel))
private def curve22049a0 : Chart := ⟨22049,1985632,2603185,297317828258233583545314911519464594609,30245972654608308184132298411358474672,356216277437324825632898498424517655829712,54587238737802289972932087555619482673,5553128582387394236363988772599670273,-149364446415995242,-9768573958286692633005789026103798019974870719933591179819,367825509106844703,24056130998185684917243458685038022707932612696846545481999,732633,78,21⟩
private def box22049a0 := curve22049a0.asBox
private theorem pass22049a0 : window curve22049a0 box22049a0 qs29 0 22=true := by decide +kernel
private theorem no22049a0 {u v:ℤ} : ¬ Parameters curve22049a0 u v := by
  apply misses (b:=box22049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22049a0
private def curve22049a1 : Chart := ⟨22049,1985632,2603185,1123826453079015464427634777686822968664058379327765993,114326222328418081116158570491471656050671069807945392,1346455670092753258769556310155260192750624114227478995040,105858315575600547351864854580922871438538333203908961,10768905900595526140623114714586000268764991433564041,-10271604680269578167091786,-1302735010335715063168051979001686900119553629557851260069331841956935124526274255,-15192014098367688607152421,-1926784495656616405264445798497604249222391204204597978771888641725903827787433489,732633,75,22⟩
private def box22049a1 := curve22049a1.asBox
private theorem pass22049a1 : window curve22049a1 box22049a1 qs29 0 23=true := by decide +kernel
private theorem no22049a1 {u v:ℤ} : ¬ Parameters curve22049a1 u v := by
  apply misses (b:=box22049a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22049a1
private def shape22049o0 : Shape 22049:=doubleShape curve22049a0 curve22049a1 17 1297 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no22049a0 no22049a1
private def shape22049o1 : Shape 22049:=badShape 22049 17 2237807 2389880 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic22049 : PowerfulEuclid.Cube.Primitive.SquareGoal 22049:=squareGoal (by decide +kernel) (clearNorm 22049 17 (by norm_num) (by decide) (by decide) [shape22049o0,shape22049o1] (by decide +kernel))
private def curve22129a0 : Chart := ⟨22129,3141892,982305,7437661,2821824,10370872730,3160357,1199029,-6,-26440296401,247,1088458868508,730646,212,7⟩
private def box22129a0 := curve22129a0.asBox
private theorem pass22129a0 : window curve22129a0 box22129a0 qs29 0 8=true := by decide +kernel
private theorem no22129a0 {u v:ℤ} : ¬ Parameters curve22129a0 u v := by
  apply misses (b:=box22129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22129a0
private def shape22129o0 : Shape 22129:=primeShape curve22129a0 (by
  constructor
  · change Nat.Prime 22129;norm_num
  · decide +kernel) no22129a0
theorem viaConic22129 : PowerfulEuclid.Cube.Primitive.SquareGoal 22129:=squareGoal (by decide +kernel) (clearNorm 22129 22129 (by norm_num) (by decide) (by decide) [shape22129o0] (by decide +kernel))
private def curve22193a0 : Chart := ⟨22193,3113476,1112191,274634629,7992000,479322706454,-118641713,-3452531,-215,44519325344446,391,-80963052138039,729065,42,25⟩
private def box22193a0 := curve22193a0.asBox
private theorem pass22193a0 : window curve22193a0 box22193a0 qs29 0 26=true := by decide +kernel
private theorem no22193a0 {u v:ℤ} : ¬ Parameters curve22193a0 u v := by
  apply misses (b:=box22193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22193a0
private def shape22193o0 : Shape 22193:=primeShape curve22193a0 (by
  constructor
  · change Nat.Prime 22193;norm_num
  · decide +kernel) no22193a0
theorem viaConic22193 : PowerfulEuclid.Cube.Primitive.SquareGoal 22193:=squareGoal (by decide +kernel) (clearNorm 22193 22193 (by norm_num) (by decide) (by decide) [shape22193o0] (by decide +kernel))
private def curve22273a0 : Chart := ⟨22273,2511449,2177604,17817866176829,761968750000,27142924864670703,-4374395925010,-187068022731,13208,-88014879817327342317,169029,-1126367892235237987924,727100,70,19⟩
private def box22273a0 := curve22273a0.asBox
private theorem pass22273a0 : window curve22273a0 box22273a0 qs29 0 20=true := by decide +kernel
private theorem no22273a0 {u v:ℤ} : ¬ Parameters curve22273a0 u v := by
  apply misses (b:=box22273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass22273a0
private def shape22273o0 : Shape 22273:=primeShape curve22273a0 (by
  constructor
  · change Nat.Prime 22273;norm_num
  · decide +kernel) no22273a0
theorem viaConic22273 : PowerfulEuclid.Cube.Primitive.SquareGoal 22273:=squareGoal (by decide +kernel) (clearNorm 22273 22273 (by norm_num) (by decide) (by decide) [shape22273o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,19,0,3,0,11,3,7,5,3,0,29,3,5,7,3,11,0,3,71,19,3,0,5,3,67,0,3,5,23,3,0]
private def accepted : List ℕ:=[21809,21841,21937,22049,22129,22193,22273]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1361+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1361 {b : ℕ} (lo : 21777≤b) (hi : b<22289) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1361,by omega⟩
  have eq : 16*(1361+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic21809
  · exact viaConic21841
  · exact viaConic21937
  · exact viaConic22049
  · exact viaConic22129
  · exact viaConic22193
  · exact viaConic22273
#print axioms conicRange1361
end PrimeQuartic191889.AllSmall
