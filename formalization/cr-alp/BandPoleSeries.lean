import PoleSeries
import BandDigammaBoxes
import BandPoleBoxes

/-!
# Pole constants and pole series at the 049 band modes 86..205

`lam<j>` (in `PoleConst`) and `es<E><j>` (in `PoleSeries`), each mode in its own parity.
-/

namespace CRALP.PoleConst

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

noncomputable def lamBox086 : Grid := minus (minus d086.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam086 : Encl lamBox086 (CRALP.PoleGamma.Lam 86) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb086 gb0
noncomputable def lamBox087 : Grid := minus (minus d087.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam087 : Encl lamBox087 (CRALP.PoleGamma.Lam 87) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb087 gb0
noncomputable def lamBox088 : Grid := minus (minus d088.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam088 : Encl lamBox088 (CRALP.PoleGamma.Lam 88) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb088 gb0
noncomputable def lamBox089 : Grid := minus (minus d089.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam089 : Encl lamBox089 (CRALP.PoleGamma.Lam 89) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb089 gb0
noncomputable def lamBox090 : Grid := minus (minus d090.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam090 : Encl lamBox090 (CRALP.PoleGamma.Lam 90) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb090 gb0
noncomputable def lamBox091 : Grid := minus (minus d091.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam091 : Encl lamBox091 (CRALP.PoleGamma.Lam 91) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb091 gb0
noncomputable def lamBox092 : Grid := minus (minus d092.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam092 : Encl lamBox092 (CRALP.PoleGamma.Lam 92) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb092 gb0
noncomputable def lamBox093 : Grid := minus (minus d093.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam093 : Encl lamBox093 (CRALP.PoleGamma.Lam 93) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb093 gb0
noncomputable def lamBox094 : Grid := minus (minus d094.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam094 : Encl lamBox094 (CRALP.PoleGamma.Lam 94) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb094 gb0
noncomputable def lamBox095 : Grid := minus (minus d095.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam095 : Encl lamBox095 (CRALP.PoleGamma.Lam 95) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb095 gb0
noncomputable def lamBox096 : Grid := minus (minus d096.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam096 : Encl lamBox096 (CRALP.PoleGamma.Lam 96) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb096 gb0
noncomputable def lamBox097 : Grid := minus (minus d097.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam097 : Encl lamBox097 (CRALP.PoleGamma.Lam 97) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb097 gb0
noncomputable def lamBox098 : Grid := minus (minus d098.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam098 : Encl lamBox098 (CRALP.PoleGamma.Lam 98) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb098 gb0
noncomputable def lamBox099 : Grid := minus (minus d099.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam099 : Encl lamBox099 (CRALP.PoleGamma.Lam 99) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb099 gb0
noncomputable def lamBox100 : Grid := minus (minus d100.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam100 : Encl lamBox100 (CRALP.PoleGamma.Lam 100) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb100 gb0
noncomputable def lamBox101 : Grid := minus (minus d101.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam101 : Encl lamBox101 (CRALP.PoleGamma.Lam 101) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb101 gb0
noncomputable def lamBox102 : Grid := minus (minus d102.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam102 : Encl lamBox102 (CRALP.PoleGamma.Lam 102) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb102 gb0
noncomputable def lamBox103 : Grid := minus (minus d103.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam103 : Encl lamBox103 (CRALP.PoleGamma.Lam 103) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb103 gb0
noncomputable def lamBox104 : Grid := minus (minus d104.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam104 : Encl lamBox104 (CRALP.PoleGamma.Lam 104) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb104 gb0
noncomputable def lamBox105 : Grid := minus (minus d105.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam105 : Encl lamBox105 (CRALP.PoleGamma.Lam 105) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb105 gb0
noncomputable def lamBox106 : Grid := minus (minus d106.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam106 : Encl lamBox106 (CRALP.PoleGamma.Lam 106) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb106 gb0
noncomputable def lamBox107 : Grid := minus (minus d107.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam107 : Encl lamBox107 (CRALP.PoleGamma.Lam 107) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb107 gb0
noncomputable def lamBox108 : Grid := minus (minus d108.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam108 : Encl lamBox108 (CRALP.PoleGamma.Lam 108) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb108 gb0
noncomputable def lamBox109 : Grid := minus (minus d109.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam109 : Encl lamBox109 (CRALP.PoleGamma.Lam 109) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb109 gb0
noncomputable def lamBox110 : Grid := minus (minus d110.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam110 : Encl lamBox110 (CRALP.PoleGamma.Lam 110) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb110 gb0
noncomputable def lamBox111 : Grid := minus (minus d111.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam111 : Encl lamBox111 (CRALP.PoleGamma.Lam 111) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb111 gb0
noncomputable def lamBox112 : Grid := minus (minus d112.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam112 : Encl lamBox112 (CRALP.PoleGamma.Lam 112) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb112 gb0
noncomputable def lamBox113 : Grid := minus (minus d113.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam113 : Encl lamBox113 (CRALP.PoleGamma.Lam 113) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb113 gb0
noncomputable def lamBox114 : Grid := minus (minus d114.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam114 : Encl lamBox114 (CRALP.PoleGamma.Lam 114) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb114 gb0
noncomputable def lamBox115 : Grid := minus (minus d115.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam115 : Encl lamBox115 (CRALP.PoleGamma.Lam 115) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb115 gb0
noncomputable def lamBox116 : Grid := minus (minus d116.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam116 : Encl lamBox116 (CRALP.PoleGamma.Lam 116) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb116 gb0
noncomputable def lamBox117 : Grid := minus (minus d117.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam117 : Encl lamBox117 (CRALP.PoleGamma.Lam 117) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb117 gb0
noncomputable def lamBox118 : Grid := minus (minus d118.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam118 : Encl lamBox118 (CRALP.PoleGamma.Lam 118) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb118 gb0
noncomputable def lamBox119 : Grid := minus (minus d119.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam119 : Encl lamBox119 (CRALP.PoleGamma.Lam 119) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb119 gb0
noncomputable def lamBox120 : Grid := minus (minus d120.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam120 : Encl lamBox120 (CRALP.PoleGamma.Lam 120) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb120 gb0
noncomputable def lamBox121 : Grid := minus (minus d121.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam121 : Encl lamBox121 (CRALP.PoleGamma.Lam 121) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb121 gb0
noncomputable def lamBox122 : Grid := minus (minus d122.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam122 : Encl lamBox122 (CRALP.PoleGamma.Lam 122) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb122 gb0
noncomputable def lamBox123 : Grid := minus (minus d123.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam123 : Encl lamBox123 (CRALP.PoleGamma.Lam 123) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb123 gb0
noncomputable def lamBox124 : Grid := minus (minus d124.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam124 : Encl lamBox124 (CRALP.PoleGamma.Lam 124) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb124 gb0
noncomputable def lamBox125 : Grid := minus (minus d125.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam125 : Encl lamBox125 (CRALP.PoleGamma.Lam 125) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb125 gb0
noncomputable def lamBox126 : Grid := minus (minus d126.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam126 : Encl lamBox126 (CRALP.PoleGamma.Lam 126) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb126 gb0
noncomputable def lamBox127 : Grid := minus (minus d127.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam127 : Encl lamBox127 (CRALP.PoleGamma.Lam 127) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb127 gb0
noncomputable def lamBox128 : Grid := minus (minus d128.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam128 : Encl lamBox128 (CRALP.PoleGamma.Lam 128) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb128 gb0
noncomputable def lamBox129 : Grid := minus (minus d129.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam129 : Encl lamBox129 (CRALP.PoleGamma.Lam 129) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb129 gb0
noncomputable def lamBox130 : Grid := minus (minus d130.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam130 : Encl lamBox130 (CRALP.PoleGamma.Lam 130) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb130 gb0
noncomputable def lamBox131 : Grid := minus (minus d131.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam131 : Encl lamBox131 (CRALP.PoleGamma.Lam 131) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb131 gb0
noncomputable def lamBox132 : Grid := minus (minus d132.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam132 : Encl lamBox132 (CRALP.PoleGamma.Lam 132) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb132 gb0
noncomputable def lamBox133 : Grid := minus (minus d133.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam133 : Encl lamBox133 (CRALP.PoleGamma.Lam 133) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb133 gb0
noncomputable def lamBox134 : Grid := minus (minus d134.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam134 : Encl lamBox134 (CRALP.PoleGamma.Lam 134) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb134 gb0
noncomputable def lamBox135 : Grid := minus (minus d135.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam135 : Encl lamBox135 (CRALP.PoleGamma.Lam 135) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb135 gb0
noncomputable def lamBox136 : Grid := minus (minus d136.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam136 : Encl lamBox136 (CRALP.PoleGamma.Lam 136) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb136 gb0
noncomputable def lamBox137 : Grid := minus (minus d137.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam137 : Encl lamBox137 (CRALP.PoleGamma.Lam 137) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb137 gb0
noncomputable def lamBox138 : Grid := minus (minus d138.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam138 : Encl lamBox138 (CRALP.PoleGamma.Lam 138) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb138 gb0
noncomputable def lamBox139 : Grid := minus (minus d139.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam139 : Encl lamBox139 (CRALP.PoleGamma.Lam 139) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb139 gb0
noncomputable def lamBox140 : Grid := minus (minus d140.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam140 : Encl lamBox140 (CRALP.PoleGamma.Lam 140) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb140 gb0
noncomputable def lamBox141 : Grid := minus (minus d141.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam141 : Encl lamBox141 (CRALP.PoleGamma.Lam 141) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb141 gb0
noncomputable def lamBox142 : Grid := minus (minus d142.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam142 : Encl lamBox142 (CRALP.PoleGamma.Lam 142) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb142 gb0
noncomputable def lamBox143 : Grid := minus (minus d143.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam143 : Encl lamBox143 (CRALP.PoleGamma.Lam 143) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb143 gb0
noncomputable def lamBox144 : Grid := minus (minus d144.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam144 : Encl lamBox144 (CRALP.PoleGamma.Lam 144) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb144 gb0
noncomputable def lamBox145 : Grid := minus (minus d145.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam145 : Encl lamBox145 (CRALP.PoleGamma.Lam 145) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb145 gb0
noncomputable def lamBox146 : Grid := minus (minus d146.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam146 : Encl lamBox146 (CRALP.PoleGamma.Lam 146) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb146 gb0
noncomputable def lamBox147 : Grid := minus (minus d147.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam147 : Encl lamBox147 (CRALP.PoleGamma.Lam 147) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb147 gb0
noncomputable def lamBox148 : Grid := minus (minus d148.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam148 : Encl lamBox148 (CRALP.PoleGamma.Lam 148) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb148 gb0
noncomputable def lamBox149 : Grid := minus (minus d149.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam149 : Encl lamBox149 (CRALP.PoleGamma.Lam 149) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb149 gb0
noncomputable def lamBox150 : Grid := minus (minus d150.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam150 : Encl lamBox150 (CRALP.PoleGamma.Lam 150) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb150 gb0
noncomputable def lamBox151 : Grid := minus (minus d151.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam151 : Encl lamBox151 (CRALP.PoleGamma.Lam 151) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb151 gb0
noncomputable def lamBox152 : Grid := minus (minus d152.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam152 : Encl lamBox152 (CRALP.PoleGamma.Lam 152) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb152 gb0
noncomputable def lamBox153 : Grid := minus (minus d153.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam153 : Encl lamBox153 (CRALP.PoleGamma.Lam 153) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb153 gb0
noncomputable def lamBox154 : Grid := minus (minus d154.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam154 : Encl lamBox154 (CRALP.PoleGamma.Lam 154) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb154 gb0
noncomputable def lamBox155 : Grid := minus (minus d155.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam155 : Encl lamBox155 (CRALP.PoleGamma.Lam 155) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb155 gb0
noncomputable def lamBox156 : Grid := minus (minus d156.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam156 : Encl lamBox156 (CRALP.PoleGamma.Lam 156) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb156 gb0
noncomputable def lamBox157 : Grid := minus (minus d157.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam157 : Encl lamBox157 (CRALP.PoleGamma.Lam 157) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb157 gb0
noncomputable def lamBox158 : Grid := minus (minus d158.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam158 : Encl lamBox158 (CRALP.PoleGamma.Lam 158) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb158 gb0
noncomputable def lamBox159 : Grid := minus (minus d159.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam159 : Encl lamBox159 (CRALP.PoleGamma.Lam 159) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb159 gb0
noncomputable def lamBox160 : Grid := minus (minus d160.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam160 : Encl lamBox160 (CRALP.PoleGamma.Lam 160) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb160 gb0
noncomputable def lamBox161 : Grid := minus (minus d161.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam161 : Encl lamBox161 (CRALP.PoleGamma.Lam 161) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb161 gb0
noncomputable def lamBox162 : Grid := minus (minus d162.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam162 : Encl lamBox162 (CRALP.PoleGamma.Lam 162) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb162 gb0
noncomputable def lamBox163 : Grid := minus (minus d163.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam163 : Encl lamBox163 (CRALP.PoleGamma.Lam 163) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb163 gb0
noncomputable def lamBox164 : Grid := minus (minus d164.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam164 : Encl lamBox164 (CRALP.PoleGamma.Lam 164) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb164 gb0
noncomputable def lamBox165 : Grid := minus (minus d165.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam165 : Encl lamBox165 (CRALP.PoleGamma.Lam 165) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb165 gb0
noncomputable def lamBox166 : Grid := minus (minus d166.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam166 : Encl lamBox166 (CRALP.PoleGamma.Lam 166) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb166 gb0
noncomputable def lamBox167 : Grid := minus (minus d167.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam167 : Encl lamBox167 (CRALP.PoleGamma.Lam 167) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb167 gb0
noncomputable def lamBox168 : Grid := minus (minus d168.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam168 : Encl lamBox168 (CRALP.PoleGamma.Lam 168) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb168 gb0
noncomputable def lamBox169 : Grid := minus (minus d169.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam169 : Encl lamBox169 (CRALP.PoleGamma.Lam 169) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb169 gb0
noncomputable def lamBox170 : Grid := minus (minus d170.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam170 : Encl lamBox170 (CRALP.PoleGamma.Lam 170) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb170 gb0
noncomputable def lamBox171 : Grid := minus (minus d171.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam171 : Encl lamBox171 (CRALP.PoleGamma.Lam 171) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb171 gb0
noncomputable def lamBox172 : Grid := minus (minus d172.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam172 : Encl lamBox172 (CRALP.PoleGamma.Lam 172) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb172 gb0
noncomputable def lamBox173 : Grid := minus (minus d173.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam173 : Encl lamBox173 (CRALP.PoleGamma.Lam 173) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb173 gb0
noncomputable def lamBox174 : Grid := minus (minus d174.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam174 : Encl lamBox174 (CRALP.PoleGamma.Lam 174) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb174 gb0
noncomputable def lamBox175 : Grid := minus (minus d175.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam175 : Encl lamBox175 (CRALP.PoleGamma.Lam 175) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb175 gb0
noncomputable def lamBox176 : Grid := minus (minus d176.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam176 : Encl lamBox176 (CRALP.PoleGamma.Lam 176) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb176 gb0
noncomputable def lamBox177 : Grid := minus (minus d177.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam177 : Encl lamBox177 (CRALP.PoleGamma.Lam 177) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb177 gb0
noncomputable def lamBox178 : Grid := minus (minus d178.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam178 : Encl lamBox178 (CRALP.PoleGamma.Lam 178) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb178 gb0
noncomputable def lamBox179 : Grid := minus (minus d179.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam179 : Encl lamBox179 (CRALP.PoleGamma.Lam 179) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb179 gb0
noncomputable def lamBox180 : Grid := minus (minus d180.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam180 : Encl lamBox180 (CRALP.PoleGamma.Lam 180) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb180 gb0
noncomputable def lamBox181 : Grid := minus (minus d181.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam181 : Encl lamBox181 (CRALP.PoleGamma.Lam 181) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb181 gb0
noncomputable def lamBox182 : Grid := minus (minus d182.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam182 : Encl lamBox182 (CRALP.PoleGamma.Lam 182) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb182 gb0
noncomputable def lamBox183 : Grid := minus (minus d183.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam183 : Encl lamBox183 (CRALP.PoleGamma.Lam 183) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb183 gb0
noncomputable def lamBox184 : Grid := minus (minus d184.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam184 : Encl lamBox184 (CRALP.PoleGamma.Lam 184) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb184 gb0
noncomputable def lamBox185 : Grid := minus (minus d185.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam185 : Encl lamBox185 (CRALP.PoleGamma.Lam 185) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb185 gb0
noncomputable def lamBox186 : Grid := minus (minus d186.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam186 : Encl lamBox186 (CRALP.PoleGamma.Lam 186) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb186 gb0
noncomputable def lamBox187 : Grid := minus (minus d187.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam187 : Encl lamBox187 (CRALP.PoleGamma.Lam 187) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb187 gb0
noncomputable def lamBox188 : Grid := minus (minus d188.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam188 : Encl lamBox188 (CRALP.PoleGamma.Lam 188) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb188 gb0
noncomputable def lamBox189 : Grid := minus (minus d189.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam189 : Encl lamBox189 (CRALP.PoleGamma.Lam 189) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb189 gb0
noncomputable def lamBox190 : Grid := minus (minus d190.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam190 : Encl lamBox190 (CRALP.PoleGamma.Lam 190) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb190 gb0
noncomputable def lamBox191 : Grid := minus (minus d191.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam191 : Encl lamBox191 (CRALP.PoleGamma.Lam 191) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb191 gb0
noncomputable def lamBox192 : Grid := minus (minus d192.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam192 : Encl lamBox192 (CRALP.PoleGamma.Lam 192) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb192 gb0
noncomputable def lamBox193 : Grid := minus (minus d193.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam193 : Encl lamBox193 (CRALP.PoleGamma.Lam 193) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb193 gb0
noncomputable def lamBox194 : Grid := minus (minus d194.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam194 : Encl lamBox194 (CRALP.PoleGamma.Lam 194) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb194 gb0
noncomputable def lamBox195 : Grid := minus (minus d195.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam195 : Encl lamBox195 (CRALP.PoleGamma.Lam 195) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb195 gb0
noncomputable def lamBox196 : Grid := minus (minus d196.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam196 : Encl lamBox196 (CRALP.PoleGamma.Lam 196) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb196 gb0
noncomputable def lamBox197 : Grid := minus (minus d197.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam197 : Encl lamBox197 (CRALP.PoleGamma.Lam 197) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb197 gb0
noncomputable def lamBox198 : Grid := minus (minus d198.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam198 : Encl lamBox198 (CRALP.PoleGamma.Lam 198) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb198 gb0
noncomputable def lamBox199 : Grid := minus (minus d199.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam199 : Encl lamBox199 (CRALP.PoleGamma.Lam 199) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb199 gb0
noncomputable def lamBox200 : Grid := minus (minus d200.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam200 : Encl lamBox200 (CRALP.PoleGamma.Lam 200) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb200 gb0
noncomputable def lamBox201 : Grid := minus (minus d201.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam201 : Encl lamBox201 (CRALP.PoleGamma.Lam 201) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb201 gb0
noncomputable def lamBox202 : Grid := minus (minus d202.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam202 : Encl lamBox202 (CRALP.PoleGamma.Lam 202) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb202 gb0
noncomputable def lamBox203 : Grid := minus (minus d203.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam203 : Encl lamBox203 (CRALP.PoleGamma.Lam 203) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb203 gb0
noncomputable def lamBox204 : Grid := minus (minus d204.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam204 : Encl lamBox204 (CRALP.PoleGamma.Lam 204) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb204 gb0
noncomputable def lamBox205 : Grid := minus (minus d205.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam205 : Encl lamBox205 (CRALP.PoleGamma.Lam 205) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb205 gb0

end CRALP.PoleConst

namespace CRALP.PoleSeries

open Finset CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes
  CRALP.PoleConst

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem vqPos086 : 0 < (vq 86).lo := by decide +kernel
theorem v2Pos086 : 0 < (gmul (point 2) (gmul (vBox 86) (vBox 86))).lo := by decide +kernel
theorem esF086 : Encl (esB false 86 (gdiv d086.im (twoV 86)) lamBox086) (CRALP.PoleGamma.EsP false 86) :=
  es_box false rs086 lam086 vqPos086 v2Pos086
theorem vqPos087 : 0 < (vq 87).lo := by decide +kernel
theorem v2Pos087 : 0 < (gmul (point 2) (gmul (vBox 87) (vBox 87))).lo := by decide +kernel
theorem esT087 : Encl (esB true 87 (gdiv d087.im (twoV 87)) lamBox087) (CRALP.PoleGamma.EsP true 87) :=
  es_box true rs087 lam087 vqPos087 v2Pos087
theorem vqPos088 : 0 < (vq 88).lo := by decide +kernel
theorem v2Pos088 : 0 < (gmul (point 2) (gmul (vBox 88) (vBox 88))).lo := by decide +kernel
theorem esF088 : Encl (esB false 88 (gdiv d088.im (twoV 88)) lamBox088) (CRALP.PoleGamma.EsP false 88) :=
  es_box false rs088 lam088 vqPos088 v2Pos088
theorem vqPos089 : 0 < (vq 89).lo := by decide +kernel
theorem v2Pos089 : 0 < (gmul (point 2) (gmul (vBox 89) (vBox 89))).lo := by decide +kernel
theorem esT089 : Encl (esB true 89 (gdiv d089.im (twoV 89)) lamBox089) (CRALP.PoleGamma.EsP true 89) :=
  es_box true rs089 lam089 vqPos089 v2Pos089
theorem vqPos090 : 0 < (vq 90).lo := by decide +kernel
theorem v2Pos090 : 0 < (gmul (point 2) (gmul (vBox 90) (vBox 90))).lo := by decide +kernel
theorem esF090 : Encl (esB false 90 (gdiv d090.im (twoV 90)) lamBox090) (CRALP.PoleGamma.EsP false 90) :=
  es_box false rs090 lam090 vqPos090 v2Pos090
theorem vqPos091 : 0 < (vq 91).lo := by decide +kernel
theorem v2Pos091 : 0 < (gmul (point 2) (gmul (vBox 91) (vBox 91))).lo := by decide +kernel
theorem esT091 : Encl (esB true 91 (gdiv d091.im (twoV 91)) lamBox091) (CRALP.PoleGamma.EsP true 91) :=
  es_box true rs091 lam091 vqPos091 v2Pos091
theorem vqPos092 : 0 < (vq 92).lo := by decide +kernel
theorem v2Pos092 : 0 < (gmul (point 2) (gmul (vBox 92) (vBox 92))).lo := by decide +kernel
theorem esF092 : Encl (esB false 92 (gdiv d092.im (twoV 92)) lamBox092) (CRALP.PoleGamma.EsP false 92) :=
  es_box false rs092 lam092 vqPos092 v2Pos092
theorem vqPos093 : 0 < (vq 93).lo := by decide +kernel
theorem v2Pos093 : 0 < (gmul (point 2) (gmul (vBox 93) (vBox 93))).lo := by decide +kernel
theorem esT093 : Encl (esB true 93 (gdiv d093.im (twoV 93)) lamBox093) (CRALP.PoleGamma.EsP true 93) :=
  es_box true rs093 lam093 vqPos093 v2Pos093
theorem vqPos094 : 0 < (vq 94).lo := by decide +kernel
theorem v2Pos094 : 0 < (gmul (point 2) (gmul (vBox 94) (vBox 94))).lo := by decide +kernel
theorem esF094 : Encl (esB false 94 (gdiv d094.im (twoV 94)) lamBox094) (CRALP.PoleGamma.EsP false 94) :=
  es_box false rs094 lam094 vqPos094 v2Pos094
theorem vqPos095 : 0 < (vq 95).lo := by decide +kernel
theorem v2Pos095 : 0 < (gmul (point 2) (gmul (vBox 95) (vBox 95))).lo := by decide +kernel
theorem esT095 : Encl (esB true 95 (gdiv d095.im (twoV 95)) lamBox095) (CRALP.PoleGamma.EsP true 95) :=
  es_box true rs095 lam095 vqPos095 v2Pos095
theorem vqPos096 : 0 < (vq 96).lo := by decide +kernel
theorem v2Pos096 : 0 < (gmul (point 2) (gmul (vBox 96) (vBox 96))).lo := by decide +kernel
theorem esF096 : Encl (esB false 96 (gdiv d096.im (twoV 96)) lamBox096) (CRALP.PoleGamma.EsP false 96) :=
  es_box false rs096 lam096 vqPos096 v2Pos096
theorem vqPos097 : 0 < (vq 97).lo := by decide +kernel
theorem v2Pos097 : 0 < (gmul (point 2) (gmul (vBox 97) (vBox 97))).lo := by decide +kernel
theorem esT097 : Encl (esB true 97 (gdiv d097.im (twoV 97)) lamBox097) (CRALP.PoleGamma.EsP true 97) :=
  es_box true rs097 lam097 vqPos097 v2Pos097
theorem vqPos098 : 0 < (vq 98).lo := by decide +kernel
theorem v2Pos098 : 0 < (gmul (point 2) (gmul (vBox 98) (vBox 98))).lo := by decide +kernel
theorem esF098 : Encl (esB false 98 (gdiv d098.im (twoV 98)) lamBox098) (CRALP.PoleGamma.EsP false 98) :=
  es_box false rs098 lam098 vqPos098 v2Pos098
theorem vqPos099 : 0 < (vq 99).lo := by decide +kernel
theorem v2Pos099 : 0 < (gmul (point 2) (gmul (vBox 99) (vBox 99))).lo := by decide +kernel
theorem esT099 : Encl (esB true 99 (gdiv d099.im (twoV 99)) lamBox099) (CRALP.PoleGamma.EsP true 99) :=
  es_box true rs099 lam099 vqPos099 v2Pos099
theorem vqPos100 : 0 < (vq 100).lo := by decide +kernel
theorem v2Pos100 : 0 < (gmul (point 2) (gmul (vBox 100) (vBox 100))).lo := by decide +kernel
theorem esF100 : Encl (esB false 100 (gdiv d100.im (twoV 100)) lamBox100) (CRALP.PoleGamma.EsP false 100) :=
  es_box false rs100 lam100 vqPos100 v2Pos100
theorem vqPos101 : 0 < (vq 101).lo := by decide +kernel
theorem v2Pos101 : 0 < (gmul (point 2) (gmul (vBox 101) (vBox 101))).lo := by decide +kernel
theorem esT101 : Encl (esB true 101 (gdiv d101.im (twoV 101)) lamBox101) (CRALP.PoleGamma.EsP true 101) :=
  es_box true rs101 lam101 vqPos101 v2Pos101
theorem vqPos102 : 0 < (vq 102).lo := by decide +kernel
theorem v2Pos102 : 0 < (gmul (point 2) (gmul (vBox 102) (vBox 102))).lo := by decide +kernel
theorem esF102 : Encl (esB false 102 (gdiv d102.im (twoV 102)) lamBox102) (CRALP.PoleGamma.EsP false 102) :=
  es_box false rs102 lam102 vqPos102 v2Pos102
theorem vqPos103 : 0 < (vq 103).lo := by decide +kernel
theorem v2Pos103 : 0 < (gmul (point 2) (gmul (vBox 103) (vBox 103))).lo := by decide +kernel
theorem esT103 : Encl (esB true 103 (gdiv d103.im (twoV 103)) lamBox103) (CRALP.PoleGamma.EsP true 103) :=
  es_box true rs103 lam103 vqPos103 v2Pos103
theorem vqPos104 : 0 < (vq 104).lo := by decide +kernel
theorem v2Pos104 : 0 < (gmul (point 2) (gmul (vBox 104) (vBox 104))).lo := by decide +kernel
theorem esF104 : Encl (esB false 104 (gdiv d104.im (twoV 104)) lamBox104) (CRALP.PoleGamma.EsP false 104) :=
  es_box false rs104 lam104 vqPos104 v2Pos104
theorem vqPos105 : 0 < (vq 105).lo := by decide +kernel
theorem v2Pos105 : 0 < (gmul (point 2) (gmul (vBox 105) (vBox 105))).lo := by decide +kernel
theorem esT105 : Encl (esB true 105 (gdiv d105.im (twoV 105)) lamBox105) (CRALP.PoleGamma.EsP true 105) :=
  es_box true rs105 lam105 vqPos105 v2Pos105
theorem vqPos106 : 0 < (vq 106).lo := by decide +kernel
theorem v2Pos106 : 0 < (gmul (point 2) (gmul (vBox 106) (vBox 106))).lo := by decide +kernel
theorem esF106 : Encl (esB false 106 (gdiv d106.im (twoV 106)) lamBox106) (CRALP.PoleGamma.EsP false 106) :=
  es_box false rs106 lam106 vqPos106 v2Pos106
theorem vqPos107 : 0 < (vq 107).lo := by decide +kernel
theorem v2Pos107 : 0 < (gmul (point 2) (gmul (vBox 107) (vBox 107))).lo := by decide +kernel
theorem esT107 : Encl (esB true 107 (gdiv d107.im (twoV 107)) lamBox107) (CRALP.PoleGamma.EsP true 107) :=
  es_box true rs107 lam107 vqPos107 v2Pos107
theorem vqPos108 : 0 < (vq 108).lo := by decide +kernel
theorem v2Pos108 : 0 < (gmul (point 2) (gmul (vBox 108) (vBox 108))).lo := by decide +kernel
theorem esF108 : Encl (esB false 108 (gdiv d108.im (twoV 108)) lamBox108) (CRALP.PoleGamma.EsP false 108) :=
  es_box false rs108 lam108 vqPos108 v2Pos108
theorem vqPos109 : 0 < (vq 109).lo := by decide +kernel
theorem v2Pos109 : 0 < (gmul (point 2) (gmul (vBox 109) (vBox 109))).lo := by decide +kernel
theorem esT109 : Encl (esB true 109 (gdiv d109.im (twoV 109)) lamBox109) (CRALP.PoleGamma.EsP true 109) :=
  es_box true rs109 lam109 vqPos109 v2Pos109
theorem vqPos110 : 0 < (vq 110).lo := by decide +kernel
theorem v2Pos110 : 0 < (gmul (point 2) (gmul (vBox 110) (vBox 110))).lo := by decide +kernel
theorem esF110 : Encl (esB false 110 (gdiv d110.im (twoV 110)) lamBox110) (CRALP.PoleGamma.EsP false 110) :=
  es_box false rs110 lam110 vqPos110 v2Pos110
theorem vqPos111 : 0 < (vq 111).lo := by decide +kernel
theorem v2Pos111 : 0 < (gmul (point 2) (gmul (vBox 111) (vBox 111))).lo := by decide +kernel
theorem esT111 : Encl (esB true 111 (gdiv d111.im (twoV 111)) lamBox111) (CRALP.PoleGamma.EsP true 111) :=
  es_box true rs111 lam111 vqPos111 v2Pos111
theorem vqPos112 : 0 < (vq 112).lo := by decide +kernel
theorem v2Pos112 : 0 < (gmul (point 2) (gmul (vBox 112) (vBox 112))).lo := by decide +kernel
theorem esF112 : Encl (esB false 112 (gdiv d112.im (twoV 112)) lamBox112) (CRALP.PoleGamma.EsP false 112) :=
  es_box false rs112 lam112 vqPos112 v2Pos112
theorem vqPos113 : 0 < (vq 113).lo := by decide +kernel
theorem v2Pos113 : 0 < (gmul (point 2) (gmul (vBox 113) (vBox 113))).lo := by decide +kernel
theorem esT113 : Encl (esB true 113 (gdiv d113.im (twoV 113)) lamBox113) (CRALP.PoleGamma.EsP true 113) :=
  es_box true rs113 lam113 vqPos113 v2Pos113
theorem vqPos114 : 0 < (vq 114).lo := by decide +kernel
theorem v2Pos114 : 0 < (gmul (point 2) (gmul (vBox 114) (vBox 114))).lo := by decide +kernel
theorem esF114 : Encl (esB false 114 (gdiv d114.im (twoV 114)) lamBox114) (CRALP.PoleGamma.EsP false 114) :=
  es_box false rs114 lam114 vqPos114 v2Pos114
theorem vqPos115 : 0 < (vq 115).lo := by decide +kernel
theorem v2Pos115 : 0 < (gmul (point 2) (gmul (vBox 115) (vBox 115))).lo := by decide +kernel
theorem esT115 : Encl (esB true 115 (gdiv d115.im (twoV 115)) lamBox115) (CRALP.PoleGamma.EsP true 115) :=
  es_box true rs115 lam115 vqPos115 v2Pos115
theorem vqPos116 : 0 < (vq 116).lo := by decide +kernel
theorem v2Pos116 : 0 < (gmul (point 2) (gmul (vBox 116) (vBox 116))).lo := by decide +kernel
theorem esF116 : Encl (esB false 116 (gdiv d116.im (twoV 116)) lamBox116) (CRALP.PoleGamma.EsP false 116) :=
  es_box false rs116 lam116 vqPos116 v2Pos116
theorem vqPos117 : 0 < (vq 117).lo := by decide +kernel
theorem v2Pos117 : 0 < (gmul (point 2) (gmul (vBox 117) (vBox 117))).lo := by decide +kernel
theorem esT117 : Encl (esB true 117 (gdiv d117.im (twoV 117)) lamBox117) (CRALP.PoleGamma.EsP true 117) :=
  es_box true rs117 lam117 vqPos117 v2Pos117
theorem vqPos118 : 0 < (vq 118).lo := by decide +kernel
theorem v2Pos118 : 0 < (gmul (point 2) (gmul (vBox 118) (vBox 118))).lo := by decide +kernel
theorem esF118 : Encl (esB false 118 (gdiv d118.im (twoV 118)) lamBox118) (CRALP.PoleGamma.EsP false 118) :=
  es_box false rs118 lam118 vqPos118 v2Pos118
theorem vqPos119 : 0 < (vq 119).lo := by decide +kernel
theorem v2Pos119 : 0 < (gmul (point 2) (gmul (vBox 119) (vBox 119))).lo := by decide +kernel
theorem esT119 : Encl (esB true 119 (gdiv d119.im (twoV 119)) lamBox119) (CRALP.PoleGamma.EsP true 119) :=
  es_box true rs119 lam119 vqPos119 v2Pos119
theorem vqPos120 : 0 < (vq 120).lo := by decide +kernel
theorem v2Pos120 : 0 < (gmul (point 2) (gmul (vBox 120) (vBox 120))).lo := by decide +kernel
theorem esF120 : Encl (esB false 120 (gdiv d120.im (twoV 120)) lamBox120) (CRALP.PoleGamma.EsP false 120) :=
  es_box false rs120 lam120 vqPos120 v2Pos120
theorem vqPos121 : 0 < (vq 121).lo := by decide +kernel
theorem v2Pos121 : 0 < (gmul (point 2) (gmul (vBox 121) (vBox 121))).lo := by decide +kernel
theorem esT121 : Encl (esB true 121 (gdiv d121.im (twoV 121)) lamBox121) (CRALP.PoleGamma.EsP true 121) :=
  es_box true rs121 lam121 vqPos121 v2Pos121
theorem vqPos122 : 0 < (vq 122).lo := by decide +kernel
theorem v2Pos122 : 0 < (gmul (point 2) (gmul (vBox 122) (vBox 122))).lo := by decide +kernel
theorem esF122 : Encl (esB false 122 (gdiv d122.im (twoV 122)) lamBox122) (CRALP.PoleGamma.EsP false 122) :=
  es_box false rs122 lam122 vqPos122 v2Pos122
theorem vqPos123 : 0 < (vq 123).lo := by decide +kernel
theorem v2Pos123 : 0 < (gmul (point 2) (gmul (vBox 123) (vBox 123))).lo := by decide +kernel
theorem esT123 : Encl (esB true 123 (gdiv d123.im (twoV 123)) lamBox123) (CRALP.PoleGamma.EsP true 123) :=
  es_box true rs123 lam123 vqPos123 v2Pos123
theorem vqPos124 : 0 < (vq 124).lo := by decide +kernel
theorem v2Pos124 : 0 < (gmul (point 2) (gmul (vBox 124) (vBox 124))).lo := by decide +kernel
theorem esF124 : Encl (esB false 124 (gdiv d124.im (twoV 124)) lamBox124) (CRALP.PoleGamma.EsP false 124) :=
  es_box false rs124 lam124 vqPos124 v2Pos124
theorem vqPos125 : 0 < (vq 125).lo := by decide +kernel
theorem v2Pos125 : 0 < (gmul (point 2) (gmul (vBox 125) (vBox 125))).lo := by decide +kernel
theorem esT125 : Encl (esB true 125 (gdiv d125.im (twoV 125)) lamBox125) (CRALP.PoleGamma.EsP true 125) :=
  es_box true rs125 lam125 vqPos125 v2Pos125
theorem vqPos126 : 0 < (vq 126).lo := by decide +kernel
theorem v2Pos126 : 0 < (gmul (point 2) (gmul (vBox 126) (vBox 126))).lo := by decide +kernel
theorem esF126 : Encl (esB false 126 (gdiv d126.im (twoV 126)) lamBox126) (CRALP.PoleGamma.EsP false 126) :=
  es_box false rs126 lam126 vqPos126 v2Pos126
theorem vqPos127 : 0 < (vq 127).lo := by decide +kernel
theorem v2Pos127 : 0 < (gmul (point 2) (gmul (vBox 127) (vBox 127))).lo := by decide +kernel
theorem esT127 : Encl (esB true 127 (gdiv d127.im (twoV 127)) lamBox127) (CRALP.PoleGamma.EsP true 127) :=
  es_box true rs127 lam127 vqPos127 v2Pos127
theorem vqPos128 : 0 < (vq 128).lo := by decide +kernel
theorem v2Pos128 : 0 < (gmul (point 2) (gmul (vBox 128) (vBox 128))).lo := by decide +kernel
theorem esF128 : Encl (esB false 128 (gdiv d128.im (twoV 128)) lamBox128) (CRALP.PoleGamma.EsP false 128) :=
  es_box false rs128 lam128 vqPos128 v2Pos128
theorem vqPos129 : 0 < (vq 129).lo := by decide +kernel
theorem v2Pos129 : 0 < (gmul (point 2) (gmul (vBox 129) (vBox 129))).lo := by decide +kernel
theorem esT129 : Encl (esB true 129 (gdiv d129.im (twoV 129)) lamBox129) (CRALP.PoleGamma.EsP true 129) :=
  es_box true rs129 lam129 vqPos129 v2Pos129
theorem vqPos130 : 0 < (vq 130).lo := by decide +kernel
theorem v2Pos130 : 0 < (gmul (point 2) (gmul (vBox 130) (vBox 130))).lo := by decide +kernel
theorem esF130 : Encl (esB false 130 (gdiv d130.im (twoV 130)) lamBox130) (CRALP.PoleGamma.EsP false 130) :=
  es_box false rs130 lam130 vqPos130 v2Pos130
theorem vqPos131 : 0 < (vq 131).lo := by decide +kernel
theorem v2Pos131 : 0 < (gmul (point 2) (gmul (vBox 131) (vBox 131))).lo := by decide +kernel
theorem esT131 : Encl (esB true 131 (gdiv d131.im (twoV 131)) lamBox131) (CRALP.PoleGamma.EsP true 131) :=
  es_box true rs131 lam131 vqPos131 v2Pos131
theorem vqPos132 : 0 < (vq 132).lo := by decide +kernel
theorem v2Pos132 : 0 < (gmul (point 2) (gmul (vBox 132) (vBox 132))).lo := by decide +kernel
theorem esF132 : Encl (esB false 132 (gdiv d132.im (twoV 132)) lamBox132) (CRALP.PoleGamma.EsP false 132) :=
  es_box false rs132 lam132 vqPos132 v2Pos132
theorem vqPos133 : 0 < (vq 133).lo := by decide +kernel
theorem v2Pos133 : 0 < (gmul (point 2) (gmul (vBox 133) (vBox 133))).lo := by decide +kernel
theorem esT133 : Encl (esB true 133 (gdiv d133.im (twoV 133)) lamBox133) (CRALP.PoleGamma.EsP true 133) :=
  es_box true rs133 lam133 vqPos133 v2Pos133
theorem vqPos134 : 0 < (vq 134).lo := by decide +kernel
theorem v2Pos134 : 0 < (gmul (point 2) (gmul (vBox 134) (vBox 134))).lo := by decide +kernel
theorem esF134 : Encl (esB false 134 (gdiv d134.im (twoV 134)) lamBox134) (CRALP.PoleGamma.EsP false 134) :=
  es_box false rs134 lam134 vqPos134 v2Pos134
theorem vqPos135 : 0 < (vq 135).lo := by decide +kernel
theorem v2Pos135 : 0 < (gmul (point 2) (gmul (vBox 135) (vBox 135))).lo := by decide +kernel
theorem esT135 : Encl (esB true 135 (gdiv d135.im (twoV 135)) lamBox135) (CRALP.PoleGamma.EsP true 135) :=
  es_box true rs135 lam135 vqPos135 v2Pos135
theorem vqPos136 : 0 < (vq 136).lo := by decide +kernel
theorem v2Pos136 : 0 < (gmul (point 2) (gmul (vBox 136) (vBox 136))).lo := by decide +kernel
theorem esF136 : Encl (esB false 136 (gdiv d136.im (twoV 136)) lamBox136) (CRALP.PoleGamma.EsP false 136) :=
  es_box false rs136 lam136 vqPos136 v2Pos136
theorem vqPos137 : 0 < (vq 137).lo := by decide +kernel
theorem v2Pos137 : 0 < (gmul (point 2) (gmul (vBox 137) (vBox 137))).lo := by decide +kernel
theorem esT137 : Encl (esB true 137 (gdiv d137.im (twoV 137)) lamBox137) (CRALP.PoleGamma.EsP true 137) :=
  es_box true rs137 lam137 vqPos137 v2Pos137
theorem vqPos138 : 0 < (vq 138).lo := by decide +kernel
theorem v2Pos138 : 0 < (gmul (point 2) (gmul (vBox 138) (vBox 138))).lo := by decide +kernel
theorem esF138 : Encl (esB false 138 (gdiv d138.im (twoV 138)) lamBox138) (CRALP.PoleGamma.EsP false 138) :=
  es_box false rs138 lam138 vqPos138 v2Pos138
theorem vqPos139 : 0 < (vq 139).lo := by decide +kernel
theorem v2Pos139 : 0 < (gmul (point 2) (gmul (vBox 139) (vBox 139))).lo := by decide +kernel
theorem esT139 : Encl (esB true 139 (gdiv d139.im (twoV 139)) lamBox139) (CRALP.PoleGamma.EsP true 139) :=
  es_box true rs139 lam139 vqPos139 v2Pos139
theorem vqPos140 : 0 < (vq 140).lo := by decide +kernel
theorem v2Pos140 : 0 < (gmul (point 2) (gmul (vBox 140) (vBox 140))).lo := by decide +kernel
theorem esF140 : Encl (esB false 140 (gdiv d140.im (twoV 140)) lamBox140) (CRALP.PoleGamma.EsP false 140) :=
  es_box false rs140 lam140 vqPos140 v2Pos140
theorem vqPos141 : 0 < (vq 141).lo := by decide +kernel
theorem v2Pos141 : 0 < (gmul (point 2) (gmul (vBox 141) (vBox 141))).lo := by decide +kernel
theorem esT141 : Encl (esB true 141 (gdiv d141.im (twoV 141)) lamBox141) (CRALP.PoleGamma.EsP true 141) :=
  es_box true rs141 lam141 vqPos141 v2Pos141
theorem vqPos142 : 0 < (vq 142).lo := by decide +kernel
theorem v2Pos142 : 0 < (gmul (point 2) (gmul (vBox 142) (vBox 142))).lo := by decide +kernel
theorem esF142 : Encl (esB false 142 (gdiv d142.im (twoV 142)) lamBox142) (CRALP.PoleGamma.EsP false 142) :=
  es_box false rs142 lam142 vqPos142 v2Pos142
theorem vqPos143 : 0 < (vq 143).lo := by decide +kernel
theorem v2Pos143 : 0 < (gmul (point 2) (gmul (vBox 143) (vBox 143))).lo := by decide +kernel
theorem esT143 : Encl (esB true 143 (gdiv d143.im (twoV 143)) lamBox143) (CRALP.PoleGamma.EsP true 143) :=
  es_box true rs143 lam143 vqPos143 v2Pos143
theorem vqPos144 : 0 < (vq 144).lo := by decide +kernel
theorem v2Pos144 : 0 < (gmul (point 2) (gmul (vBox 144) (vBox 144))).lo := by decide +kernel
theorem esF144 : Encl (esB false 144 (gdiv d144.im (twoV 144)) lamBox144) (CRALP.PoleGamma.EsP false 144) :=
  es_box false rs144 lam144 vqPos144 v2Pos144
theorem vqPos145 : 0 < (vq 145).lo := by decide +kernel
theorem v2Pos145 : 0 < (gmul (point 2) (gmul (vBox 145) (vBox 145))).lo := by decide +kernel
theorem esT145 : Encl (esB true 145 (gdiv d145.im (twoV 145)) lamBox145) (CRALP.PoleGamma.EsP true 145) :=
  es_box true rs145 lam145 vqPos145 v2Pos145
theorem vqPos146 : 0 < (vq 146).lo := by decide +kernel
theorem v2Pos146 : 0 < (gmul (point 2) (gmul (vBox 146) (vBox 146))).lo := by decide +kernel
theorem esF146 : Encl (esB false 146 (gdiv d146.im (twoV 146)) lamBox146) (CRALP.PoleGamma.EsP false 146) :=
  es_box false rs146 lam146 vqPos146 v2Pos146
theorem vqPos147 : 0 < (vq 147).lo := by decide +kernel
theorem v2Pos147 : 0 < (gmul (point 2) (gmul (vBox 147) (vBox 147))).lo := by decide +kernel
theorem esT147 : Encl (esB true 147 (gdiv d147.im (twoV 147)) lamBox147) (CRALP.PoleGamma.EsP true 147) :=
  es_box true rs147 lam147 vqPos147 v2Pos147
theorem vqPos148 : 0 < (vq 148).lo := by decide +kernel
theorem v2Pos148 : 0 < (gmul (point 2) (gmul (vBox 148) (vBox 148))).lo := by decide +kernel
theorem esF148 : Encl (esB false 148 (gdiv d148.im (twoV 148)) lamBox148) (CRALP.PoleGamma.EsP false 148) :=
  es_box false rs148 lam148 vqPos148 v2Pos148
theorem vqPos149 : 0 < (vq 149).lo := by decide +kernel
theorem v2Pos149 : 0 < (gmul (point 2) (gmul (vBox 149) (vBox 149))).lo := by decide +kernel
theorem esT149 : Encl (esB true 149 (gdiv d149.im (twoV 149)) lamBox149) (CRALP.PoleGamma.EsP true 149) :=
  es_box true rs149 lam149 vqPos149 v2Pos149
theorem vqPos150 : 0 < (vq 150).lo := by decide +kernel
theorem v2Pos150 : 0 < (gmul (point 2) (gmul (vBox 150) (vBox 150))).lo := by decide +kernel
theorem esF150 : Encl (esB false 150 (gdiv d150.im (twoV 150)) lamBox150) (CRALP.PoleGamma.EsP false 150) :=
  es_box false rs150 lam150 vqPos150 v2Pos150
theorem vqPos151 : 0 < (vq 151).lo := by decide +kernel
theorem v2Pos151 : 0 < (gmul (point 2) (gmul (vBox 151) (vBox 151))).lo := by decide +kernel
theorem esT151 : Encl (esB true 151 (gdiv d151.im (twoV 151)) lamBox151) (CRALP.PoleGamma.EsP true 151) :=
  es_box true rs151 lam151 vqPos151 v2Pos151
theorem vqPos152 : 0 < (vq 152).lo := by decide +kernel
theorem v2Pos152 : 0 < (gmul (point 2) (gmul (vBox 152) (vBox 152))).lo := by decide +kernel
theorem esF152 : Encl (esB false 152 (gdiv d152.im (twoV 152)) lamBox152) (CRALP.PoleGamma.EsP false 152) :=
  es_box false rs152 lam152 vqPos152 v2Pos152
theorem vqPos153 : 0 < (vq 153).lo := by decide +kernel
theorem v2Pos153 : 0 < (gmul (point 2) (gmul (vBox 153) (vBox 153))).lo := by decide +kernel
theorem esT153 : Encl (esB true 153 (gdiv d153.im (twoV 153)) lamBox153) (CRALP.PoleGamma.EsP true 153) :=
  es_box true rs153 lam153 vqPos153 v2Pos153
theorem vqPos154 : 0 < (vq 154).lo := by decide +kernel
theorem v2Pos154 : 0 < (gmul (point 2) (gmul (vBox 154) (vBox 154))).lo := by decide +kernel
theorem esF154 : Encl (esB false 154 (gdiv d154.im (twoV 154)) lamBox154) (CRALP.PoleGamma.EsP false 154) :=
  es_box false rs154 lam154 vqPos154 v2Pos154
theorem vqPos155 : 0 < (vq 155).lo := by decide +kernel
theorem v2Pos155 : 0 < (gmul (point 2) (gmul (vBox 155) (vBox 155))).lo := by decide +kernel
theorem esT155 : Encl (esB true 155 (gdiv d155.im (twoV 155)) lamBox155) (CRALP.PoleGamma.EsP true 155) :=
  es_box true rs155 lam155 vqPos155 v2Pos155
theorem vqPos156 : 0 < (vq 156).lo := by decide +kernel
theorem v2Pos156 : 0 < (gmul (point 2) (gmul (vBox 156) (vBox 156))).lo := by decide +kernel
theorem esF156 : Encl (esB false 156 (gdiv d156.im (twoV 156)) lamBox156) (CRALP.PoleGamma.EsP false 156) :=
  es_box false rs156 lam156 vqPos156 v2Pos156
theorem vqPos157 : 0 < (vq 157).lo := by decide +kernel
theorem v2Pos157 : 0 < (gmul (point 2) (gmul (vBox 157) (vBox 157))).lo := by decide +kernel
theorem esT157 : Encl (esB true 157 (gdiv d157.im (twoV 157)) lamBox157) (CRALP.PoleGamma.EsP true 157) :=
  es_box true rs157 lam157 vqPos157 v2Pos157
theorem vqPos158 : 0 < (vq 158).lo := by decide +kernel
theorem v2Pos158 : 0 < (gmul (point 2) (gmul (vBox 158) (vBox 158))).lo := by decide +kernel
theorem esF158 : Encl (esB false 158 (gdiv d158.im (twoV 158)) lamBox158) (CRALP.PoleGamma.EsP false 158) :=
  es_box false rs158 lam158 vqPos158 v2Pos158
theorem vqPos159 : 0 < (vq 159).lo := by decide +kernel
theorem v2Pos159 : 0 < (gmul (point 2) (gmul (vBox 159) (vBox 159))).lo := by decide +kernel
theorem esT159 : Encl (esB true 159 (gdiv d159.im (twoV 159)) lamBox159) (CRALP.PoleGamma.EsP true 159) :=
  es_box true rs159 lam159 vqPos159 v2Pos159
theorem vqPos160 : 0 < (vq 160).lo := by decide +kernel
theorem v2Pos160 : 0 < (gmul (point 2) (gmul (vBox 160) (vBox 160))).lo := by decide +kernel
theorem esF160 : Encl (esB false 160 (gdiv d160.im (twoV 160)) lamBox160) (CRALP.PoleGamma.EsP false 160) :=
  es_box false rs160 lam160 vqPos160 v2Pos160
theorem vqPos161 : 0 < (vq 161).lo := by decide +kernel
theorem v2Pos161 : 0 < (gmul (point 2) (gmul (vBox 161) (vBox 161))).lo := by decide +kernel
theorem esT161 : Encl (esB true 161 (gdiv d161.im (twoV 161)) lamBox161) (CRALP.PoleGamma.EsP true 161) :=
  es_box true rs161 lam161 vqPos161 v2Pos161
theorem vqPos162 : 0 < (vq 162).lo := by decide +kernel
theorem v2Pos162 : 0 < (gmul (point 2) (gmul (vBox 162) (vBox 162))).lo := by decide +kernel
theorem esF162 : Encl (esB false 162 (gdiv d162.im (twoV 162)) lamBox162) (CRALP.PoleGamma.EsP false 162) :=
  es_box false rs162 lam162 vqPos162 v2Pos162
theorem vqPos163 : 0 < (vq 163).lo := by decide +kernel
theorem v2Pos163 : 0 < (gmul (point 2) (gmul (vBox 163) (vBox 163))).lo := by decide +kernel
theorem esT163 : Encl (esB true 163 (gdiv d163.im (twoV 163)) lamBox163) (CRALP.PoleGamma.EsP true 163) :=
  es_box true rs163 lam163 vqPos163 v2Pos163
theorem vqPos164 : 0 < (vq 164).lo := by decide +kernel
theorem v2Pos164 : 0 < (gmul (point 2) (gmul (vBox 164) (vBox 164))).lo := by decide +kernel
theorem esF164 : Encl (esB false 164 (gdiv d164.im (twoV 164)) lamBox164) (CRALP.PoleGamma.EsP false 164) :=
  es_box false rs164 lam164 vqPos164 v2Pos164
theorem vqPos165 : 0 < (vq 165).lo := by decide +kernel
theorem v2Pos165 : 0 < (gmul (point 2) (gmul (vBox 165) (vBox 165))).lo := by decide +kernel
theorem esT165 : Encl (esB true 165 (gdiv d165.im (twoV 165)) lamBox165) (CRALP.PoleGamma.EsP true 165) :=
  es_box true rs165 lam165 vqPos165 v2Pos165
theorem vqPos166 : 0 < (vq 166).lo := by decide +kernel
theorem v2Pos166 : 0 < (gmul (point 2) (gmul (vBox 166) (vBox 166))).lo := by decide +kernel
theorem esF166 : Encl (esB false 166 (gdiv d166.im (twoV 166)) lamBox166) (CRALP.PoleGamma.EsP false 166) :=
  es_box false rs166 lam166 vqPos166 v2Pos166
theorem vqPos167 : 0 < (vq 167).lo := by decide +kernel
theorem v2Pos167 : 0 < (gmul (point 2) (gmul (vBox 167) (vBox 167))).lo := by decide +kernel
theorem esT167 : Encl (esB true 167 (gdiv d167.im (twoV 167)) lamBox167) (CRALP.PoleGamma.EsP true 167) :=
  es_box true rs167 lam167 vqPos167 v2Pos167
theorem vqPos168 : 0 < (vq 168).lo := by decide +kernel
theorem v2Pos168 : 0 < (gmul (point 2) (gmul (vBox 168) (vBox 168))).lo := by decide +kernel
theorem esF168 : Encl (esB false 168 (gdiv d168.im (twoV 168)) lamBox168) (CRALP.PoleGamma.EsP false 168) :=
  es_box false rs168 lam168 vqPos168 v2Pos168
theorem vqPos169 : 0 < (vq 169).lo := by decide +kernel
theorem v2Pos169 : 0 < (gmul (point 2) (gmul (vBox 169) (vBox 169))).lo := by decide +kernel
theorem esT169 : Encl (esB true 169 (gdiv d169.im (twoV 169)) lamBox169) (CRALP.PoleGamma.EsP true 169) :=
  es_box true rs169 lam169 vqPos169 v2Pos169
theorem vqPos170 : 0 < (vq 170).lo := by decide +kernel
theorem v2Pos170 : 0 < (gmul (point 2) (gmul (vBox 170) (vBox 170))).lo := by decide +kernel
theorem esF170 : Encl (esB false 170 (gdiv d170.im (twoV 170)) lamBox170) (CRALP.PoleGamma.EsP false 170) :=
  es_box false rs170 lam170 vqPos170 v2Pos170
theorem vqPos171 : 0 < (vq 171).lo := by decide +kernel
theorem v2Pos171 : 0 < (gmul (point 2) (gmul (vBox 171) (vBox 171))).lo := by decide +kernel
theorem esT171 : Encl (esB true 171 (gdiv d171.im (twoV 171)) lamBox171) (CRALP.PoleGamma.EsP true 171) :=
  es_box true rs171 lam171 vqPos171 v2Pos171
theorem vqPos172 : 0 < (vq 172).lo := by decide +kernel
theorem v2Pos172 : 0 < (gmul (point 2) (gmul (vBox 172) (vBox 172))).lo := by decide +kernel
theorem esF172 : Encl (esB false 172 (gdiv d172.im (twoV 172)) lamBox172) (CRALP.PoleGamma.EsP false 172) :=
  es_box false rs172 lam172 vqPos172 v2Pos172
theorem vqPos173 : 0 < (vq 173).lo := by decide +kernel
theorem v2Pos173 : 0 < (gmul (point 2) (gmul (vBox 173) (vBox 173))).lo := by decide +kernel
theorem esT173 : Encl (esB true 173 (gdiv d173.im (twoV 173)) lamBox173) (CRALP.PoleGamma.EsP true 173) :=
  es_box true rs173 lam173 vqPos173 v2Pos173
theorem vqPos174 : 0 < (vq 174).lo := by decide +kernel
theorem v2Pos174 : 0 < (gmul (point 2) (gmul (vBox 174) (vBox 174))).lo := by decide +kernel
theorem esF174 : Encl (esB false 174 (gdiv d174.im (twoV 174)) lamBox174) (CRALP.PoleGamma.EsP false 174) :=
  es_box false rs174 lam174 vqPos174 v2Pos174
theorem vqPos175 : 0 < (vq 175).lo := by decide +kernel
theorem v2Pos175 : 0 < (gmul (point 2) (gmul (vBox 175) (vBox 175))).lo := by decide +kernel
theorem esT175 : Encl (esB true 175 (gdiv d175.im (twoV 175)) lamBox175) (CRALP.PoleGamma.EsP true 175) :=
  es_box true rs175 lam175 vqPos175 v2Pos175
theorem vqPos176 : 0 < (vq 176).lo := by decide +kernel
theorem v2Pos176 : 0 < (gmul (point 2) (gmul (vBox 176) (vBox 176))).lo := by decide +kernel
theorem esF176 : Encl (esB false 176 (gdiv d176.im (twoV 176)) lamBox176) (CRALP.PoleGamma.EsP false 176) :=
  es_box false rs176 lam176 vqPos176 v2Pos176
theorem vqPos177 : 0 < (vq 177).lo := by decide +kernel
theorem v2Pos177 : 0 < (gmul (point 2) (gmul (vBox 177) (vBox 177))).lo := by decide +kernel
theorem esT177 : Encl (esB true 177 (gdiv d177.im (twoV 177)) lamBox177) (CRALP.PoleGamma.EsP true 177) :=
  es_box true rs177 lam177 vqPos177 v2Pos177
theorem vqPos178 : 0 < (vq 178).lo := by decide +kernel
theorem v2Pos178 : 0 < (gmul (point 2) (gmul (vBox 178) (vBox 178))).lo := by decide +kernel
theorem esF178 : Encl (esB false 178 (gdiv d178.im (twoV 178)) lamBox178) (CRALP.PoleGamma.EsP false 178) :=
  es_box false rs178 lam178 vqPos178 v2Pos178
theorem vqPos179 : 0 < (vq 179).lo := by decide +kernel
theorem v2Pos179 : 0 < (gmul (point 2) (gmul (vBox 179) (vBox 179))).lo := by decide +kernel
theorem esT179 : Encl (esB true 179 (gdiv d179.im (twoV 179)) lamBox179) (CRALP.PoleGamma.EsP true 179) :=
  es_box true rs179 lam179 vqPos179 v2Pos179
theorem vqPos180 : 0 < (vq 180).lo := by decide +kernel
theorem v2Pos180 : 0 < (gmul (point 2) (gmul (vBox 180) (vBox 180))).lo := by decide +kernel
theorem esF180 : Encl (esB false 180 (gdiv d180.im (twoV 180)) lamBox180) (CRALP.PoleGamma.EsP false 180) :=
  es_box false rs180 lam180 vqPos180 v2Pos180
theorem vqPos181 : 0 < (vq 181).lo := by decide +kernel
theorem v2Pos181 : 0 < (gmul (point 2) (gmul (vBox 181) (vBox 181))).lo := by decide +kernel
theorem esT181 : Encl (esB true 181 (gdiv d181.im (twoV 181)) lamBox181) (CRALP.PoleGamma.EsP true 181) :=
  es_box true rs181 lam181 vqPos181 v2Pos181
theorem vqPos182 : 0 < (vq 182).lo := by decide +kernel
theorem v2Pos182 : 0 < (gmul (point 2) (gmul (vBox 182) (vBox 182))).lo := by decide +kernel
theorem esF182 : Encl (esB false 182 (gdiv d182.im (twoV 182)) lamBox182) (CRALP.PoleGamma.EsP false 182) :=
  es_box false rs182 lam182 vqPos182 v2Pos182
theorem vqPos183 : 0 < (vq 183).lo := by decide +kernel
theorem v2Pos183 : 0 < (gmul (point 2) (gmul (vBox 183) (vBox 183))).lo := by decide +kernel
theorem esT183 : Encl (esB true 183 (gdiv d183.im (twoV 183)) lamBox183) (CRALP.PoleGamma.EsP true 183) :=
  es_box true rs183 lam183 vqPos183 v2Pos183
theorem vqPos184 : 0 < (vq 184).lo := by decide +kernel
theorem v2Pos184 : 0 < (gmul (point 2) (gmul (vBox 184) (vBox 184))).lo := by decide +kernel
theorem esF184 : Encl (esB false 184 (gdiv d184.im (twoV 184)) lamBox184) (CRALP.PoleGamma.EsP false 184) :=
  es_box false rs184 lam184 vqPos184 v2Pos184
theorem vqPos185 : 0 < (vq 185).lo := by decide +kernel
theorem v2Pos185 : 0 < (gmul (point 2) (gmul (vBox 185) (vBox 185))).lo := by decide +kernel
theorem esT185 : Encl (esB true 185 (gdiv d185.im (twoV 185)) lamBox185) (CRALP.PoleGamma.EsP true 185) :=
  es_box true rs185 lam185 vqPos185 v2Pos185
theorem vqPos186 : 0 < (vq 186).lo := by decide +kernel
theorem v2Pos186 : 0 < (gmul (point 2) (gmul (vBox 186) (vBox 186))).lo := by decide +kernel
theorem esF186 : Encl (esB false 186 (gdiv d186.im (twoV 186)) lamBox186) (CRALP.PoleGamma.EsP false 186) :=
  es_box false rs186 lam186 vqPos186 v2Pos186
theorem vqPos187 : 0 < (vq 187).lo := by decide +kernel
theorem v2Pos187 : 0 < (gmul (point 2) (gmul (vBox 187) (vBox 187))).lo := by decide +kernel
theorem esT187 : Encl (esB true 187 (gdiv d187.im (twoV 187)) lamBox187) (CRALP.PoleGamma.EsP true 187) :=
  es_box true rs187 lam187 vqPos187 v2Pos187
theorem vqPos188 : 0 < (vq 188).lo := by decide +kernel
theorem v2Pos188 : 0 < (gmul (point 2) (gmul (vBox 188) (vBox 188))).lo := by decide +kernel
theorem esF188 : Encl (esB false 188 (gdiv d188.im (twoV 188)) lamBox188) (CRALP.PoleGamma.EsP false 188) :=
  es_box false rs188 lam188 vqPos188 v2Pos188
theorem vqPos189 : 0 < (vq 189).lo := by decide +kernel
theorem v2Pos189 : 0 < (gmul (point 2) (gmul (vBox 189) (vBox 189))).lo := by decide +kernel
theorem esT189 : Encl (esB true 189 (gdiv d189.im (twoV 189)) lamBox189) (CRALP.PoleGamma.EsP true 189) :=
  es_box true rs189 lam189 vqPos189 v2Pos189
theorem vqPos190 : 0 < (vq 190).lo := by decide +kernel
theorem v2Pos190 : 0 < (gmul (point 2) (gmul (vBox 190) (vBox 190))).lo := by decide +kernel
theorem esF190 : Encl (esB false 190 (gdiv d190.im (twoV 190)) lamBox190) (CRALP.PoleGamma.EsP false 190) :=
  es_box false rs190 lam190 vqPos190 v2Pos190
theorem vqPos191 : 0 < (vq 191).lo := by decide +kernel
theorem v2Pos191 : 0 < (gmul (point 2) (gmul (vBox 191) (vBox 191))).lo := by decide +kernel
theorem esT191 : Encl (esB true 191 (gdiv d191.im (twoV 191)) lamBox191) (CRALP.PoleGamma.EsP true 191) :=
  es_box true rs191 lam191 vqPos191 v2Pos191
theorem vqPos192 : 0 < (vq 192).lo := by decide +kernel
theorem v2Pos192 : 0 < (gmul (point 2) (gmul (vBox 192) (vBox 192))).lo := by decide +kernel
theorem esF192 : Encl (esB false 192 (gdiv d192.im (twoV 192)) lamBox192) (CRALP.PoleGamma.EsP false 192) :=
  es_box false rs192 lam192 vqPos192 v2Pos192
theorem vqPos193 : 0 < (vq 193).lo := by decide +kernel
theorem v2Pos193 : 0 < (gmul (point 2) (gmul (vBox 193) (vBox 193))).lo := by decide +kernel
theorem esT193 : Encl (esB true 193 (gdiv d193.im (twoV 193)) lamBox193) (CRALP.PoleGamma.EsP true 193) :=
  es_box true rs193 lam193 vqPos193 v2Pos193
theorem vqPos194 : 0 < (vq 194).lo := by decide +kernel
theorem v2Pos194 : 0 < (gmul (point 2) (gmul (vBox 194) (vBox 194))).lo := by decide +kernel
theorem esF194 : Encl (esB false 194 (gdiv d194.im (twoV 194)) lamBox194) (CRALP.PoleGamma.EsP false 194) :=
  es_box false rs194 lam194 vqPos194 v2Pos194
theorem vqPos195 : 0 < (vq 195).lo := by decide +kernel
theorem v2Pos195 : 0 < (gmul (point 2) (gmul (vBox 195) (vBox 195))).lo := by decide +kernel
theorem esT195 : Encl (esB true 195 (gdiv d195.im (twoV 195)) lamBox195) (CRALP.PoleGamma.EsP true 195) :=
  es_box true rs195 lam195 vqPos195 v2Pos195
theorem vqPos196 : 0 < (vq 196).lo := by decide +kernel
theorem v2Pos196 : 0 < (gmul (point 2) (gmul (vBox 196) (vBox 196))).lo := by decide +kernel
theorem esF196 : Encl (esB false 196 (gdiv d196.im (twoV 196)) lamBox196) (CRALP.PoleGamma.EsP false 196) :=
  es_box false rs196 lam196 vqPos196 v2Pos196
theorem vqPos197 : 0 < (vq 197).lo := by decide +kernel
theorem v2Pos197 : 0 < (gmul (point 2) (gmul (vBox 197) (vBox 197))).lo := by decide +kernel
theorem esT197 : Encl (esB true 197 (gdiv d197.im (twoV 197)) lamBox197) (CRALP.PoleGamma.EsP true 197) :=
  es_box true rs197 lam197 vqPos197 v2Pos197
theorem vqPos198 : 0 < (vq 198).lo := by decide +kernel
theorem v2Pos198 : 0 < (gmul (point 2) (gmul (vBox 198) (vBox 198))).lo := by decide +kernel
theorem esF198 : Encl (esB false 198 (gdiv d198.im (twoV 198)) lamBox198) (CRALP.PoleGamma.EsP false 198) :=
  es_box false rs198 lam198 vqPos198 v2Pos198
theorem vqPos199 : 0 < (vq 199).lo := by decide +kernel
theorem v2Pos199 : 0 < (gmul (point 2) (gmul (vBox 199) (vBox 199))).lo := by decide +kernel
theorem esT199 : Encl (esB true 199 (gdiv d199.im (twoV 199)) lamBox199) (CRALP.PoleGamma.EsP true 199) :=
  es_box true rs199 lam199 vqPos199 v2Pos199
theorem vqPos200 : 0 < (vq 200).lo := by decide +kernel
theorem v2Pos200 : 0 < (gmul (point 2) (gmul (vBox 200) (vBox 200))).lo := by decide +kernel
theorem esF200 : Encl (esB false 200 (gdiv d200.im (twoV 200)) lamBox200) (CRALP.PoleGamma.EsP false 200) :=
  es_box false rs200 lam200 vqPos200 v2Pos200
theorem vqPos201 : 0 < (vq 201).lo := by decide +kernel
theorem v2Pos201 : 0 < (gmul (point 2) (gmul (vBox 201) (vBox 201))).lo := by decide +kernel
theorem esT201 : Encl (esB true 201 (gdiv d201.im (twoV 201)) lamBox201) (CRALP.PoleGamma.EsP true 201) :=
  es_box true rs201 lam201 vqPos201 v2Pos201
theorem vqPos202 : 0 < (vq 202).lo := by decide +kernel
theorem v2Pos202 : 0 < (gmul (point 2) (gmul (vBox 202) (vBox 202))).lo := by decide +kernel
theorem esF202 : Encl (esB false 202 (gdiv d202.im (twoV 202)) lamBox202) (CRALP.PoleGamma.EsP false 202) :=
  es_box false rs202 lam202 vqPos202 v2Pos202
theorem vqPos203 : 0 < (vq 203).lo := by decide +kernel
theorem v2Pos203 : 0 < (gmul (point 2) (gmul (vBox 203) (vBox 203))).lo := by decide +kernel
theorem esT203 : Encl (esB true 203 (gdiv d203.im (twoV 203)) lamBox203) (CRALP.PoleGamma.EsP true 203) :=
  es_box true rs203 lam203 vqPos203 v2Pos203
theorem vqPos204 : 0 < (vq 204).lo := by decide +kernel
theorem v2Pos204 : 0 < (gmul (point 2) (gmul (vBox 204) (vBox 204))).lo := by decide +kernel
theorem esF204 : Encl (esB false 204 (gdiv d204.im (twoV 204)) lamBox204) (CRALP.PoleGamma.EsP false 204) :=
  es_box false rs204 lam204 vqPos204 v2Pos204
theorem vqPos205 : 0 < (vq 205).lo := by decide +kernel
theorem v2Pos205 : 0 < (gmul (point 2) (gmul (vBox 205) (vBox 205))).lo := by decide +kernel
theorem esT205 : Encl (esB true 205 (gdiv d205.im (twoV 205)) lamBox205) (CRALP.PoleGamma.EsP true 205) :=
  es_box true rs205 lam205 vqPos205 v2Pos205

end CRALP.PoleSeries

#print axioms CRALP.PoleConst.lam086
#print axioms CRALP.PoleConst.lam087
#print axioms CRALP.PoleConst.lam088
#print axioms CRALP.PoleConst.lam089
#print axioms CRALP.PoleConst.lam090
#print axioms CRALP.PoleConst.lam091
#print axioms CRALP.PoleConst.lam092
#print axioms CRALP.PoleConst.lam093
#print axioms CRALP.PoleConst.lam094
#print axioms CRALP.PoleConst.lam095
#print axioms CRALP.PoleConst.lam096
#print axioms CRALP.PoleConst.lam097
#print axioms CRALP.PoleConst.lam098
#print axioms CRALP.PoleConst.lam099
#print axioms CRALP.PoleConst.lam100
#print axioms CRALP.PoleConst.lam101
#print axioms CRALP.PoleConst.lam102
#print axioms CRALP.PoleConst.lam103
#print axioms CRALP.PoleConst.lam104
#print axioms CRALP.PoleConst.lam105
#print axioms CRALP.PoleConst.lam106
#print axioms CRALP.PoleConst.lam107
#print axioms CRALP.PoleConst.lam108
#print axioms CRALP.PoleConst.lam109
#print axioms CRALP.PoleConst.lam110
#print axioms CRALP.PoleConst.lam111
#print axioms CRALP.PoleConst.lam112
#print axioms CRALP.PoleConst.lam113
#print axioms CRALP.PoleConst.lam114
#print axioms CRALP.PoleConst.lam115
#print axioms CRALP.PoleConst.lam116
#print axioms CRALP.PoleConst.lam117
#print axioms CRALP.PoleConst.lam118
#print axioms CRALP.PoleConst.lam119
#print axioms CRALP.PoleConst.lam120
#print axioms CRALP.PoleConst.lam121
#print axioms CRALP.PoleConst.lam122
#print axioms CRALP.PoleConst.lam123
#print axioms CRALP.PoleConst.lam124
#print axioms CRALP.PoleConst.lam125
#print axioms CRALP.PoleConst.lam126
#print axioms CRALP.PoleConst.lam127
#print axioms CRALP.PoleConst.lam128
#print axioms CRALP.PoleConst.lam129
#print axioms CRALP.PoleConst.lam130
#print axioms CRALP.PoleConst.lam131
#print axioms CRALP.PoleConst.lam132
#print axioms CRALP.PoleConst.lam133
#print axioms CRALP.PoleConst.lam134
#print axioms CRALP.PoleConst.lam135
#print axioms CRALP.PoleConst.lam136
#print axioms CRALP.PoleConst.lam137
#print axioms CRALP.PoleConst.lam138
#print axioms CRALP.PoleConst.lam139
#print axioms CRALP.PoleConst.lam140
#print axioms CRALP.PoleConst.lam141
#print axioms CRALP.PoleConst.lam142
#print axioms CRALP.PoleConst.lam143
#print axioms CRALP.PoleConst.lam144
#print axioms CRALP.PoleConst.lam145
#print axioms CRALP.PoleConst.lam146
#print axioms CRALP.PoleConst.lam147
#print axioms CRALP.PoleConst.lam148
#print axioms CRALP.PoleConst.lam149
#print axioms CRALP.PoleConst.lam150
#print axioms CRALP.PoleConst.lam151
#print axioms CRALP.PoleConst.lam152
#print axioms CRALP.PoleConst.lam153
#print axioms CRALP.PoleConst.lam154
#print axioms CRALP.PoleConst.lam155
#print axioms CRALP.PoleConst.lam156
#print axioms CRALP.PoleConst.lam157
#print axioms CRALP.PoleConst.lam158
#print axioms CRALP.PoleConst.lam159
#print axioms CRALP.PoleConst.lam160
#print axioms CRALP.PoleConst.lam161
#print axioms CRALP.PoleConst.lam162
#print axioms CRALP.PoleConst.lam163
#print axioms CRALP.PoleConst.lam164
#print axioms CRALP.PoleConst.lam165
#print axioms CRALP.PoleConst.lam166
#print axioms CRALP.PoleConst.lam167
#print axioms CRALP.PoleConst.lam168
#print axioms CRALP.PoleConst.lam169
#print axioms CRALP.PoleConst.lam170
#print axioms CRALP.PoleConst.lam171
#print axioms CRALP.PoleConst.lam172
#print axioms CRALP.PoleConst.lam173
#print axioms CRALP.PoleConst.lam174
#print axioms CRALP.PoleConst.lam175
#print axioms CRALP.PoleConst.lam176
#print axioms CRALP.PoleConst.lam177
#print axioms CRALP.PoleConst.lam178
#print axioms CRALP.PoleConst.lam179
#print axioms CRALP.PoleConst.lam180
#print axioms CRALP.PoleConst.lam181
#print axioms CRALP.PoleConst.lam182
#print axioms CRALP.PoleConst.lam183
#print axioms CRALP.PoleConst.lam184
#print axioms CRALP.PoleConst.lam185
#print axioms CRALP.PoleConst.lam186
#print axioms CRALP.PoleConst.lam187
#print axioms CRALP.PoleConst.lam188
#print axioms CRALP.PoleConst.lam189
#print axioms CRALP.PoleConst.lam190
#print axioms CRALP.PoleConst.lam191
#print axioms CRALP.PoleConst.lam192
#print axioms CRALP.PoleConst.lam193
#print axioms CRALP.PoleConst.lam194
#print axioms CRALP.PoleConst.lam195
#print axioms CRALP.PoleConst.lam196
#print axioms CRALP.PoleConst.lam197
#print axioms CRALP.PoleConst.lam198
#print axioms CRALP.PoleConst.lam199
#print axioms CRALP.PoleConst.lam200
#print axioms CRALP.PoleConst.lam201
#print axioms CRALP.PoleConst.lam202
#print axioms CRALP.PoleConst.lam203
#print axioms CRALP.PoleConst.lam204
#print axioms CRALP.PoleConst.lam205
#print axioms CRALP.PoleSeries.esF086
#print axioms CRALP.PoleSeries.esT087
#print axioms CRALP.PoleSeries.esF088
#print axioms CRALP.PoleSeries.esT089
#print axioms CRALP.PoleSeries.esF090
#print axioms CRALP.PoleSeries.esT091
#print axioms CRALP.PoleSeries.esF092
#print axioms CRALP.PoleSeries.esT093
#print axioms CRALP.PoleSeries.esF094
#print axioms CRALP.PoleSeries.esT095
#print axioms CRALP.PoleSeries.esF096
#print axioms CRALP.PoleSeries.esT097
#print axioms CRALP.PoleSeries.esF098
#print axioms CRALP.PoleSeries.esT099
#print axioms CRALP.PoleSeries.esF100
#print axioms CRALP.PoleSeries.esT101
#print axioms CRALP.PoleSeries.esF102
#print axioms CRALP.PoleSeries.esT103
#print axioms CRALP.PoleSeries.esF104
#print axioms CRALP.PoleSeries.esT105
#print axioms CRALP.PoleSeries.esF106
#print axioms CRALP.PoleSeries.esT107
#print axioms CRALP.PoleSeries.esF108
#print axioms CRALP.PoleSeries.esT109
#print axioms CRALP.PoleSeries.esF110
#print axioms CRALP.PoleSeries.esT111
#print axioms CRALP.PoleSeries.esF112
#print axioms CRALP.PoleSeries.esT113
#print axioms CRALP.PoleSeries.esF114
#print axioms CRALP.PoleSeries.esT115
#print axioms CRALP.PoleSeries.esF116
#print axioms CRALP.PoleSeries.esT117
#print axioms CRALP.PoleSeries.esF118
#print axioms CRALP.PoleSeries.esT119
#print axioms CRALP.PoleSeries.esF120
#print axioms CRALP.PoleSeries.esT121
#print axioms CRALP.PoleSeries.esF122
#print axioms CRALP.PoleSeries.esT123
#print axioms CRALP.PoleSeries.esF124
#print axioms CRALP.PoleSeries.esT125
#print axioms CRALP.PoleSeries.esF126
#print axioms CRALP.PoleSeries.esT127
#print axioms CRALP.PoleSeries.esF128
#print axioms CRALP.PoleSeries.esT129
#print axioms CRALP.PoleSeries.esF130
#print axioms CRALP.PoleSeries.esT131
#print axioms CRALP.PoleSeries.esF132
#print axioms CRALP.PoleSeries.esT133
#print axioms CRALP.PoleSeries.esF134
#print axioms CRALP.PoleSeries.esT135
#print axioms CRALP.PoleSeries.esF136
#print axioms CRALP.PoleSeries.esT137
#print axioms CRALP.PoleSeries.esF138
#print axioms CRALP.PoleSeries.esT139
#print axioms CRALP.PoleSeries.esF140
#print axioms CRALP.PoleSeries.esT141
#print axioms CRALP.PoleSeries.esF142
#print axioms CRALP.PoleSeries.esT143
#print axioms CRALP.PoleSeries.esF144
#print axioms CRALP.PoleSeries.esT145
#print axioms CRALP.PoleSeries.esF146
#print axioms CRALP.PoleSeries.esT147
#print axioms CRALP.PoleSeries.esF148
#print axioms CRALP.PoleSeries.esT149
#print axioms CRALP.PoleSeries.esF150
#print axioms CRALP.PoleSeries.esT151
#print axioms CRALP.PoleSeries.esF152
#print axioms CRALP.PoleSeries.esT153
#print axioms CRALP.PoleSeries.esF154
#print axioms CRALP.PoleSeries.esT155
#print axioms CRALP.PoleSeries.esF156
#print axioms CRALP.PoleSeries.esT157
#print axioms CRALP.PoleSeries.esF158
#print axioms CRALP.PoleSeries.esT159
#print axioms CRALP.PoleSeries.esF160
#print axioms CRALP.PoleSeries.esT161
#print axioms CRALP.PoleSeries.esF162
#print axioms CRALP.PoleSeries.esT163
#print axioms CRALP.PoleSeries.esF164
#print axioms CRALP.PoleSeries.esT165
#print axioms CRALP.PoleSeries.esF166
#print axioms CRALP.PoleSeries.esT167
#print axioms CRALP.PoleSeries.esF168
#print axioms CRALP.PoleSeries.esT169
#print axioms CRALP.PoleSeries.esF170
#print axioms CRALP.PoleSeries.esT171
#print axioms CRALP.PoleSeries.esF172
#print axioms CRALP.PoleSeries.esT173
#print axioms CRALP.PoleSeries.esF174
#print axioms CRALP.PoleSeries.esT175
#print axioms CRALP.PoleSeries.esF176
#print axioms CRALP.PoleSeries.esT177
#print axioms CRALP.PoleSeries.esF178
#print axioms CRALP.PoleSeries.esT179
#print axioms CRALP.PoleSeries.esF180
#print axioms CRALP.PoleSeries.esT181
#print axioms CRALP.PoleSeries.esF182
#print axioms CRALP.PoleSeries.esT183
#print axioms CRALP.PoleSeries.esF184
#print axioms CRALP.PoleSeries.esT185
#print axioms CRALP.PoleSeries.esF186
#print axioms CRALP.PoleSeries.esT187
#print axioms CRALP.PoleSeries.esF188
#print axioms CRALP.PoleSeries.esT189
#print axioms CRALP.PoleSeries.esF190
#print axioms CRALP.PoleSeries.esT191
#print axioms CRALP.PoleSeries.esF192
#print axioms CRALP.PoleSeries.esT193
#print axioms CRALP.PoleSeries.esF194
#print axioms CRALP.PoleSeries.esT195
#print axioms CRALP.PoleSeries.esF196
#print axioms CRALP.PoleSeries.esT197
#print axioms CRALP.PoleSeries.esF198
#print axioms CRALP.PoleSeries.esT199
#print axioms CRALP.PoleSeries.esF200
#print axioms CRALP.PoleSeries.esT201
#print axioms CRALP.PoleSeries.esF202
#print axioms CRALP.PoleSeries.esT203
#print axioms CRALP.PoleSeries.esF204
#print axioms CRALP.PoleSeries.esT205
