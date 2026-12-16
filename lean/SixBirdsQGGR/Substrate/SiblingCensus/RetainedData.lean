import SixBirdsQGGR.Substrate.SiblingCensus.AmplitudeCensus
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily InputCode BornCalculus.Census

/-- This proposition is evaluated against the actual imported source constants. -/
def RawPairCheck (C : RawCase) : Prop := C.z 0 ≠ C.z 4 ∨ C.z 0 ≠ C.z 8

instance rawPairCheckDecidable (C : RawCase) : Decidable (RawPairCheck C) := by
  unfold RawPairCheck
  infer_instance

def selectedJ (a : Fin 2122) : Fin 32 :=
  if (censusCase a).raw.z 0 ≠ (censusCase a).raw.z 4 then 4 else 8

theorem raw_pair_shard_000 : ∀ i : Fin 8,RawPairCheck (Shard000.raw i) := by decide +kernel
theorem raw_pair_shard_001 : ∀ i : Fin 8,RawPairCheck (Shard001.raw i) := by decide +kernel
theorem raw_pair_shard_002 : ∀ i : Fin 8,RawPairCheck (Shard002.raw i) := by decide +kernel
theorem raw_pair_shard_003 : ∀ i : Fin 8,RawPairCheck (Shard003.raw i) := by decide +kernel
theorem raw_pair_shard_004 : ∀ i : Fin 8,RawPairCheck (Shard004.raw i) := by decide +kernel
theorem raw_pair_shard_005 : ∀ i : Fin 8,RawPairCheck (Shard005.raw i) := by decide +kernel
theorem raw_pair_shard_006 : ∀ i : Fin 8,RawPairCheck (Shard006.raw i) := by decide +kernel
theorem raw_pair_shard_007 : ∀ i : Fin 8,RawPairCheck (Shard007.raw i) := by decide +kernel
theorem raw_pair_shard_008 : ∀ i : Fin 8,RawPairCheck (Shard008.raw i) := by decide +kernel
theorem raw_pair_shard_009 : ∀ i : Fin 8,RawPairCheck (Shard009.raw i) := by decide +kernel
theorem raw_pair_shard_010 : ∀ i : Fin 8,RawPairCheck (Shard010.raw i) := by decide +kernel
theorem raw_pair_shard_011 : ∀ i : Fin 8,RawPairCheck (Shard011.raw i) := by decide +kernel
theorem raw_pair_shard_012 : ∀ i : Fin 8,RawPairCheck (Shard012.raw i) := by decide +kernel
theorem raw_pair_shard_013 : ∀ i : Fin 8,RawPairCheck (Shard013.raw i) := by decide +kernel
theorem raw_pair_shard_014 : ∀ i : Fin 8,RawPairCheck (Shard014.raw i) := by decide +kernel
theorem raw_pair_shard_015 : ∀ i : Fin 8,RawPairCheck (Shard015.raw i) := by decide +kernel
theorem raw_pair_shard_016 : ∀ i : Fin 8,RawPairCheck (Shard016.raw i) := by decide +kernel
theorem raw_pair_shard_017 : ∀ i : Fin 8,RawPairCheck (Shard017.raw i) := by decide +kernel
theorem raw_pair_shard_018 : ∀ i : Fin 8,RawPairCheck (Shard018.raw i) := by decide +kernel
theorem raw_pair_shard_019 : ∀ i : Fin 8,RawPairCheck (Shard019.raw i) := by decide +kernel
theorem raw_pair_shard_020 : ∀ i : Fin 8,RawPairCheck (Shard020.raw i) := by decide +kernel
theorem raw_pair_shard_021 : ∀ i : Fin 8,RawPairCheck (Shard021.raw i) := by decide +kernel
theorem raw_pair_shard_022 : ∀ i : Fin 8,RawPairCheck (Shard022.raw i) := by decide +kernel
theorem raw_pair_shard_023 : ∀ i : Fin 8,RawPairCheck (Shard023.raw i) := by decide +kernel
theorem raw_pair_shard_024 : ∀ i : Fin 8,RawPairCheck (Shard024.raw i) := by decide +kernel
theorem raw_pair_shard_025 : ∀ i : Fin 8,RawPairCheck (Shard025.raw i) := by decide +kernel
theorem raw_pair_shard_026 : ∀ i : Fin 8,RawPairCheck (Shard026.raw i) := by decide +kernel
theorem raw_pair_shard_027 : ∀ i : Fin 8,RawPairCheck (Shard027.raw i) := by decide +kernel
theorem raw_pair_shard_028 : ∀ i : Fin 8,RawPairCheck (Shard028.raw i) := by decide +kernel
theorem raw_pair_shard_029 : ∀ i : Fin 8,RawPairCheck (Shard029.raw i) := by decide +kernel
theorem raw_pair_shard_030 : ∀ i : Fin 8,RawPairCheck (Shard030.raw i) := by decide +kernel
theorem raw_pair_shard_031 : ∀ i : Fin 8,RawPairCheck (Shard031.raw i) := by decide +kernel
theorem raw_pair_shard_032 : ∀ i : Fin 8,RawPairCheck (Shard032.raw i) := by decide +kernel
theorem raw_pair_shard_033 : ∀ i : Fin 8,RawPairCheck (Shard033.raw i) := by decide +kernel
theorem raw_pair_shard_034 : ∀ i : Fin 8,RawPairCheck (Shard034.raw i) := by decide +kernel
theorem raw_pair_shard_035 : ∀ i : Fin 8,RawPairCheck (Shard035.raw i) := by decide +kernel
theorem raw_pair_shard_036 : ∀ i : Fin 8,RawPairCheck (Shard036.raw i) := by decide +kernel
theorem raw_pair_shard_037 : ∀ i : Fin 8,RawPairCheck (Shard037.raw i) := by decide +kernel
theorem raw_pair_shard_038 : ∀ i : Fin 8,RawPairCheck (Shard038.raw i) := by decide +kernel
theorem raw_pair_shard_039 : ∀ i : Fin 8,RawPairCheck (Shard039.raw i) := by decide +kernel
theorem raw_pair_shard_040 : ∀ i : Fin 8,RawPairCheck (Shard040.raw i) := by decide +kernel
theorem raw_pair_shard_041 : ∀ i : Fin 8,RawPairCheck (Shard041.raw i) := by decide +kernel
theorem raw_pair_shard_042 : ∀ i : Fin 8,RawPairCheck (Shard042.raw i) := by decide +kernel
theorem raw_pair_shard_043 : ∀ i : Fin 8,RawPairCheck (Shard043.raw i) := by decide +kernel
theorem raw_pair_shard_044 : ∀ i : Fin 8,RawPairCheck (Shard044.raw i) := by decide +kernel
theorem raw_pair_shard_045 : ∀ i : Fin 8,RawPairCheck (Shard045.raw i) := by decide +kernel
theorem raw_pair_shard_046 : ∀ i : Fin 8,RawPairCheck (Shard046.raw i) := by decide +kernel
theorem raw_pair_shard_047 : ∀ i : Fin 8,RawPairCheck (Shard047.raw i) := by decide +kernel
theorem raw_pair_shard_048 : ∀ i : Fin 8,RawPairCheck (Shard048.raw i) := by decide +kernel
theorem raw_pair_shard_049 : ∀ i : Fin 8,RawPairCheck (Shard049.raw i) := by decide +kernel
theorem raw_pair_shard_050 : ∀ i : Fin 8,RawPairCheck (Shard050.raw i) := by decide +kernel
theorem raw_pair_shard_051 : ∀ i : Fin 8,RawPairCheck (Shard051.raw i) := by decide +kernel
theorem raw_pair_shard_052 : ∀ i : Fin 8,RawPairCheck (Shard052.raw i) := by decide +kernel
theorem raw_pair_shard_053 : ∀ i : Fin 8,RawPairCheck (Shard053.raw i) := by decide +kernel
theorem raw_pair_shard_054 : ∀ i : Fin 8,RawPairCheck (Shard054.raw i) := by decide +kernel
theorem raw_pair_shard_055 : ∀ i : Fin 8,RawPairCheck (Shard055.raw i) := by decide +kernel
theorem raw_pair_shard_056 : ∀ i : Fin 8,RawPairCheck (Shard056.raw i) := by decide +kernel
theorem raw_pair_shard_057 : ∀ i : Fin 8,RawPairCheck (Shard057.raw i) := by decide +kernel
theorem raw_pair_shard_058 : ∀ i : Fin 8,RawPairCheck (Shard058.raw i) := by decide +kernel
theorem raw_pair_shard_059 : ∀ i : Fin 8,RawPairCheck (Shard059.raw i) := by decide +kernel
theorem raw_pair_shard_060 : ∀ i : Fin 8,RawPairCheck (Shard060.raw i) := by decide +kernel
theorem raw_pair_shard_061 : ∀ i : Fin 8,RawPairCheck (Shard061.raw i) := by decide +kernel
theorem raw_pair_shard_062 : ∀ i : Fin 8,RawPairCheck (Shard062.raw i) := by decide +kernel
theorem raw_pair_shard_063 : ∀ i : Fin 8,RawPairCheck (Shard063.raw i) := by decide +kernel
theorem raw_pair_shard_064 : ∀ i : Fin 8,RawPairCheck (Shard064.raw i) := by decide +kernel
theorem raw_pair_shard_065 : ∀ i : Fin 8,RawPairCheck (Shard065.raw i) := by decide +kernel
theorem raw_pair_shard_066 : ∀ i : Fin 8,RawPairCheck (Shard066.raw i) := by decide +kernel
theorem raw_pair_shard_067 : ∀ i : Fin 8,RawPairCheck (Shard067.raw i) := by decide +kernel
theorem raw_pair_shard_068 : ∀ i : Fin 8,RawPairCheck (Shard068.raw i) := by decide +kernel
theorem raw_pair_shard_069 : ∀ i : Fin 8,RawPairCheck (Shard069.raw i) := by decide +kernel
theorem raw_pair_shard_070 : ∀ i : Fin 8,RawPairCheck (Shard070.raw i) := by decide +kernel
theorem raw_pair_shard_071 : ∀ i : Fin 8,RawPairCheck (Shard071.raw i) := by decide +kernel
theorem raw_pair_shard_072 : ∀ i : Fin 8,RawPairCheck (Shard072.raw i) := by decide +kernel
theorem raw_pair_shard_073 : ∀ i : Fin 8,RawPairCheck (Shard073.raw i) := by decide +kernel
theorem raw_pair_shard_074 : ∀ i : Fin 8,RawPairCheck (Shard074.raw i) := by decide +kernel
theorem raw_pair_shard_075 : ∀ i : Fin 8,RawPairCheck (Shard075.raw i) := by decide +kernel
theorem raw_pair_shard_076 : ∀ i : Fin 8,RawPairCheck (Shard076.raw i) := by decide +kernel
theorem raw_pair_shard_077 : ∀ i : Fin 8,RawPairCheck (Shard077.raw i) := by decide +kernel
theorem raw_pair_shard_078 : ∀ i : Fin 8,RawPairCheck (Shard078.raw i) := by decide +kernel
theorem raw_pair_shard_079 : ∀ i : Fin 8,RawPairCheck (Shard079.raw i) := by decide +kernel
theorem raw_pair_shard_080 : ∀ i : Fin 8,RawPairCheck (Shard080.raw i) := by decide +kernel
theorem raw_pair_shard_081 : ∀ i : Fin 8,RawPairCheck (Shard081.raw i) := by decide +kernel
theorem raw_pair_shard_082 : ∀ i : Fin 8,RawPairCheck (Shard082.raw i) := by decide +kernel
theorem raw_pair_shard_083 : ∀ i : Fin 8,RawPairCheck (Shard083.raw i) := by decide +kernel
theorem raw_pair_shard_084 : ∀ i : Fin 8,RawPairCheck (Shard084.raw i) := by decide +kernel
theorem raw_pair_shard_085 : ∀ i : Fin 8,RawPairCheck (Shard085.raw i) := by decide +kernel
theorem raw_pair_shard_086 : ∀ i : Fin 8,RawPairCheck (Shard086.raw i) := by decide +kernel
theorem raw_pair_shard_087 : ∀ i : Fin 8,RawPairCheck (Shard087.raw i) := by decide +kernel
theorem raw_pair_shard_088 : ∀ i : Fin 8,RawPairCheck (Shard088.raw i) := by decide +kernel
theorem raw_pair_shard_089 : ∀ i : Fin 8,RawPairCheck (Shard089.raw i) := by decide +kernel
theorem raw_pair_shard_090 : ∀ i : Fin 8,RawPairCheck (Shard090.raw i) := by decide +kernel
theorem raw_pair_shard_091 : ∀ i : Fin 8,RawPairCheck (Shard091.raw i) := by decide +kernel
theorem raw_pair_shard_092 : ∀ i : Fin 8,RawPairCheck (Shard092.raw i) := by decide +kernel
theorem raw_pair_shard_093 : ∀ i : Fin 8,RawPairCheck (Shard093.raw i) := by decide +kernel
theorem raw_pair_shard_094 : ∀ i : Fin 8,RawPairCheck (Shard094.raw i) := by decide +kernel
theorem raw_pair_shard_095 : ∀ i : Fin 8,RawPairCheck (Shard095.raw i) := by decide +kernel
theorem raw_pair_shard_096 : ∀ i : Fin 8,RawPairCheck (Shard096.raw i) := by decide +kernel
theorem raw_pair_shard_097 : ∀ i : Fin 8,RawPairCheck (Shard097.raw i) := by decide +kernel
theorem raw_pair_shard_098 : ∀ i : Fin 8,RawPairCheck (Shard098.raw i) := by decide +kernel
theorem raw_pair_shard_099 : ∀ i : Fin 8,RawPairCheck (Shard099.raw i) := by decide +kernel
theorem raw_pair_shard_100 : ∀ i : Fin 8,RawPairCheck (Shard100.raw i) := by decide +kernel
theorem raw_pair_shard_101 : ∀ i : Fin 8,RawPairCheck (Shard101.raw i) := by decide +kernel
theorem raw_pair_shard_102 : ∀ i : Fin 8,RawPairCheck (Shard102.raw i) := by decide +kernel
theorem raw_pair_shard_103 : ∀ i : Fin 8,RawPairCheck (Shard103.raw i) := by decide +kernel
theorem raw_pair_shard_104 : ∀ i : Fin 8,RawPairCheck (Shard104.raw i) := by decide +kernel
theorem raw_pair_shard_105 : ∀ i : Fin 8,RawPairCheck (Shard105.raw i) := by decide +kernel
theorem raw_pair_shard_106 : ∀ i : Fin 8,RawPairCheck (Shard106.raw i) := by decide +kernel
theorem raw_pair_shard_107 : ∀ i : Fin 8,RawPairCheck (Shard107.raw i) := by decide +kernel
theorem raw_pair_shard_108 : ∀ i : Fin 8,RawPairCheck (Shard108.raw i) := by decide +kernel
theorem raw_pair_shard_109 : ∀ i : Fin 8,RawPairCheck (Shard109.raw i) := by decide +kernel
theorem raw_pair_shard_110 : ∀ i : Fin 8,RawPairCheck (Shard110.raw i) := by decide +kernel
theorem raw_pair_shard_111 : ∀ i : Fin 8,RawPairCheck (Shard111.raw i) := by decide +kernel
theorem raw_pair_shard_112 : ∀ i : Fin 8,RawPairCheck (Shard112.raw i) := by decide +kernel
theorem raw_pair_shard_113 : ∀ i : Fin 8,RawPairCheck (Shard113.raw i) := by decide +kernel
theorem raw_pair_shard_114 : ∀ i : Fin 8,RawPairCheck (Shard114.raw i) := by decide +kernel
theorem raw_pair_shard_115 : ∀ i : Fin 8,RawPairCheck (Shard115.raw i) := by decide +kernel
theorem raw_pair_shard_116 : ∀ i : Fin 8,RawPairCheck (Shard116.raw i) := by decide +kernel
theorem raw_pair_shard_117 : ∀ i : Fin 8,RawPairCheck (Shard117.raw i) := by decide +kernel
theorem raw_pair_shard_118 : ∀ i : Fin 8,RawPairCheck (Shard118.raw i) := by decide +kernel
theorem raw_pair_shard_119 : ∀ i : Fin 8,RawPairCheck (Shard119.raw i) := by decide +kernel
theorem raw_pair_shard_120 : ∀ i : Fin 8,RawPairCheck (Shard120.raw i) := by decide +kernel
theorem raw_pair_shard_121 : ∀ i : Fin 8,RawPairCheck (Shard121.raw i) := by decide +kernel
theorem raw_pair_shard_122 : ∀ i : Fin 8,RawPairCheck (Shard122.raw i) := by decide +kernel
theorem raw_pair_shard_123 : ∀ i : Fin 8,RawPairCheck (Shard123.raw i) := by decide +kernel
theorem raw_pair_shard_124 : ∀ i : Fin 8,RawPairCheck (Shard124.raw i) := by decide +kernel
theorem raw_pair_shard_125 : ∀ i : Fin 8,RawPairCheck (Shard125.raw i) := by decide +kernel
theorem raw_pair_shard_126 : ∀ i : Fin 8,RawPairCheck (Shard126.raw i) := by decide +kernel
theorem raw_pair_shard_127 : ∀ i : Fin 8,RawPairCheck (Shard127.raw i) := by decide +kernel
theorem raw_pair_shard_128 : ∀ i : Fin 8,RawPairCheck (Shard128.raw i) := by decide +kernel
theorem raw_pair_shard_129 : ∀ i : Fin 8,RawPairCheck (Shard129.raw i) := by decide +kernel
theorem raw_pair_shard_130 : ∀ i : Fin 8,RawPairCheck (Shard130.raw i) := by decide +kernel
theorem raw_pair_shard_131 : ∀ i : Fin 8,RawPairCheck (Shard131.raw i) := by decide +kernel
theorem raw_pair_shard_132 : ∀ i : Fin 8,RawPairCheck (Shard132.raw i) := by decide +kernel
theorem raw_pair_shard_133 : ∀ i : Fin 8,RawPairCheck (Shard133.raw i) := by decide +kernel
theorem raw_pair_shard_134 : ∀ i : Fin 8,RawPairCheck (Shard134.raw i) := by decide +kernel
theorem raw_pair_shard_135 : ∀ i : Fin 8,RawPairCheck (Shard135.raw i) := by decide +kernel
theorem raw_pair_shard_136 : ∀ i : Fin 8,RawPairCheck (Shard136.raw i) := by decide +kernel
theorem raw_pair_shard_137 : ∀ i : Fin 8,RawPairCheck (Shard137.raw i) := by decide +kernel
theorem raw_pair_shard_138 : ∀ i : Fin 8,RawPairCheck (Shard138.raw i) := by decide +kernel
theorem raw_pair_shard_139 : ∀ i : Fin 8,RawPairCheck (Shard139.raw i) := by decide +kernel
theorem raw_pair_shard_140 : ∀ i : Fin 8,RawPairCheck (Shard140.raw i) := by decide +kernel
theorem raw_pair_shard_141 : ∀ i : Fin 8,RawPairCheck (Shard141.raw i) := by decide +kernel
theorem raw_pair_shard_142 : ∀ i : Fin 8,RawPairCheck (Shard142.raw i) := by decide +kernel
theorem raw_pair_shard_143 : ∀ i : Fin 8,RawPairCheck (Shard143.raw i) := by decide +kernel
theorem raw_pair_shard_144 : ∀ i : Fin 8,RawPairCheck (Shard144.raw i) := by decide +kernel
theorem raw_pair_shard_145 : ∀ i : Fin 8,RawPairCheck (Shard145.raw i) := by decide +kernel
theorem raw_pair_shard_146 : ∀ i : Fin 8,RawPairCheck (Shard146.raw i) := by decide +kernel
theorem raw_pair_shard_147 : ∀ i : Fin 8,RawPairCheck (Shard147.raw i) := by decide +kernel
theorem raw_pair_shard_148 : ∀ i : Fin 8,RawPairCheck (Shard148.raw i) := by decide +kernel
theorem raw_pair_shard_149 : ∀ i : Fin 8,RawPairCheck (Shard149.raw i) := by decide +kernel
theorem raw_pair_shard_150 : ∀ i : Fin 8,RawPairCheck (Shard150.raw i) := by decide +kernel
theorem raw_pair_shard_151 : ∀ i : Fin 8,RawPairCheck (Shard151.raw i) := by decide +kernel
theorem raw_pair_shard_152 : ∀ i : Fin 8,RawPairCheck (Shard152.raw i) := by decide +kernel
theorem raw_pair_shard_153 : ∀ i : Fin 8,RawPairCheck (Shard153.raw i) := by decide +kernel
theorem raw_pair_shard_154 : ∀ i : Fin 8,RawPairCheck (Shard154.raw i) := by decide +kernel
theorem raw_pair_shard_155 : ∀ i : Fin 8,RawPairCheck (Shard155.raw i) := by decide +kernel
theorem raw_pair_shard_156 : ∀ i : Fin 8,RawPairCheck (Shard156.raw i) := by decide +kernel
theorem raw_pair_shard_157 : ∀ i : Fin 8,RawPairCheck (Shard157.raw i) := by decide +kernel
theorem raw_pair_shard_158 : ∀ i : Fin 8,RawPairCheck (Shard158.raw i) := by decide +kernel
theorem raw_pair_shard_159 : ∀ i : Fin 8,RawPairCheck (Shard159.raw i) := by decide +kernel
theorem raw_pair_shard_160 : ∀ i : Fin 8,RawPairCheck (Shard160.raw i) := by decide +kernel
theorem raw_pair_shard_161 : ∀ i : Fin 8,RawPairCheck (Shard161.raw i) := by decide +kernel
theorem raw_pair_shard_162 : ∀ i : Fin 8,RawPairCheck (Shard162.raw i) := by decide +kernel
theorem raw_pair_shard_163 : ∀ i : Fin 8,RawPairCheck (Shard163.raw i) := by decide +kernel
theorem raw_pair_shard_164 : ∀ i : Fin 8,RawPairCheck (Shard164.raw i) := by decide +kernel
theorem raw_pair_shard_165 : ∀ i : Fin 8,RawPairCheck (Shard165.raw i) := by decide +kernel
theorem raw_pair_shard_166 : ∀ i : Fin 8,RawPairCheck (Shard166.raw i) := by decide +kernel
theorem raw_pair_shard_167 : ∀ i : Fin 8,RawPairCheck (Shard167.raw i) := by decide +kernel
theorem raw_pair_shard_168 : ∀ i : Fin 8,RawPairCheck (Shard168.raw i) := by decide +kernel
theorem raw_pair_shard_169 : ∀ i : Fin 8,RawPairCheck (Shard169.raw i) := by decide +kernel
theorem raw_pair_shard_170 : ∀ i : Fin 8,RawPairCheck (Shard170.raw i) := by decide +kernel
theorem raw_pair_shard_171 : ∀ i : Fin 8,RawPairCheck (Shard171.raw i) := by decide +kernel
theorem raw_pair_shard_172 : ∀ i : Fin 8,RawPairCheck (Shard172.raw i) := by decide +kernel
theorem raw_pair_shard_173 : ∀ i : Fin 8,RawPairCheck (Shard173.raw i) := by decide +kernel
theorem raw_pair_shard_174 : ∀ i : Fin 8,RawPairCheck (Shard174.raw i) := by decide +kernel
theorem raw_pair_shard_175 : ∀ i : Fin 8,RawPairCheck (Shard175.raw i) := by decide +kernel
theorem raw_pair_shard_176 : ∀ i : Fin 8,RawPairCheck (Shard176.raw i) := by decide +kernel
theorem raw_pair_shard_177 : ∀ i : Fin 8,RawPairCheck (Shard177.raw i) := by decide +kernel
theorem raw_pair_shard_178 : ∀ i : Fin 8,RawPairCheck (Shard178.raw i) := by decide +kernel
theorem raw_pair_shard_179 : ∀ i : Fin 8,RawPairCheck (Shard179.raw i) := by decide +kernel
theorem raw_pair_shard_180 : ∀ i : Fin 8,RawPairCheck (Shard180.raw i) := by decide +kernel
theorem raw_pair_shard_181 : ∀ i : Fin 8,RawPairCheck (Shard181.raw i) := by decide +kernel
theorem raw_pair_shard_182 : ∀ i : Fin 8,RawPairCheck (Shard182.raw i) := by decide +kernel
theorem raw_pair_shard_183 : ∀ i : Fin 8,RawPairCheck (Shard183.raw i) := by decide +kernel
theorem raw_pair_shard_184 : ∀ i : Fin 8,RawPairCheck (Shard184.raw i) := by decide +kernel
theorem raw_pair_shard_185 : ∀ i : Fin 8,RawPairCheck (Shard185.raw i) := by decide +kernel
theorem raw_pair_shard_186 : ∀ i : Fin 8,RawPairCheck (Shard186.raw i) := by decide +kernel
theorem raw_pair_shard_187 : ∀ i : Fin 8,RawPairCheck (Shard187.raw i) := by decide +kernel
theorem raw_pair_shard_188 : ∀ i : Fin 8,RawPairCheck (Shard188.raw i) := by decide +kernel
theorem raw_pair_shard_189 : ∀ i : Fin 8,RawPairCheck (Shard189.raw i) := by decide +kernel
theorem raw_pair_shard_190 : ∀ i : Fin 8,RawPairCheck (Shard190.raw i) := by decide +kernel
theorem raw_pair_shard_191 : ∀ i : Fin 8,RawPairCheck (Shard191.raw i) := by decide +kernel
theorem raw_pair_shard_192 : ∀ i : Fin 8,RawPairCheck (Shard192.raw i) := by decide +kernel
theorem raw_pair_shard_193 : ∀ i : Fin 8,RawPairCheck (Shard193.raw i) := by decide +kernel
theorem raw_pair_shard_194 : ∀ i : Fin 8,RawPairCheck (Shard194.raw i) := by decide +kernel
theorem raw_pair_shard_195 : ∀ i : Fin 8,RawPairCheck (Shard195.raw i) := by decide +kernel
theorem raw_pair_shard_196 : ∀ i : Fin 8,RawPairCheck (Shard196.raw i) := by decide +kernel
theorem raw_pair_shard_197 : ∀ i : Fin 8,RawPairCheck (Shard197.raw i) := by decide +kernel
theorem raw_pair_shard_198 : ∀ i : Fin 8,RawPairCheck (Shard198.raw i) := by decide +kernel
theorem raw_pair_shard_199 : ∀ i : Fin 8,RawPairCheck (Shard199.raw i) := by decide +kernel
theorem raw_pair_shard_200 : ∀ i : Fin 8,RawPairCheck (Shard200.raw i) := by decide +kernel
theorem raw_pair_shard_201 : ∀ i : Fin 8,RawPairCheck (Shard201.raw i) := by decide +kernel
theorem raw_pair_shard_202 : ∀ i : Fin 8,RawPairCheck (Shard202.raw i) := by decide +kernel
theorem raw_pair_shard_203 : ∀ i : Fin 8,RawPairCheck (Shard203.raw i) := by decide +kernel
theorem raw_pair_shard_204 : ∀ i : Fin 8,RawPairCheck (Shard204.raw i) := by decide +kernel
theorem raw_pair_shard_205 : ∀ i : Fin 8,RawPairCheck (Shard205.raw i) := by decide +kernel
theorem raw_pair_shard_206 : ∀ i : Fin 8,RawPairCheck (Shard206.raw i) := by decide +kernel
theorem raw_pair_shard_207 : ∀ i : Fin 8,RawPairCheck (Shard207.raw i) := by decide +kernel
theorem raw_pair_shard_208 : ∀ i : Fin 8,RawPairCheck (Shard208.raw i) := by decide +kernel
theorem raw_pair_shard_209 : ∀ i : Fin 8,RawPairCheck (Shard209.raw i) := by decide +kernel
theorem raw_pair_shard_210 : ∀ i : Fin 8,RawPairCheck (Shard210.raw i) := by decide +kernel
theorem raw_pair_shard_211 : ∀ i : Fin 8,RawPairCheck (Shard211.raw i) := by decide +kernel
theorem raw_pair_shard_212 : ∀ i : Fin 8,RawPairCheck (Shard212.raw i) := by decide +kernel
theorem raw_pair_shard_213 : ∀ i : Fin 8,RawPairCheck (Shard213.raw i) := by decide +kernel
theorem raw_pair_shard_214 : ∀ i : Fin 8,RawPairCheck (Shard214.raw i) := by decide +kernel
theorem raw_pair_shard_215 : ∀ i : Fin 8,RawPairCheck (Shard215.raw i) := by decide +kernel
theorem raw_pair_shard_216 : ∀ i : Fin 8,RawPairCheck (Shard216.raw i) := by decide +kernel
theorem raw_pair_shard_217 : ∀ i : Fin 8,RawPairCheck (Shard217.raw i) := by decide +kernel
theorem raw_pair_shard_218 : ∀ i : Fin 8,RawPairCheck (Shard218.raw i) := by decide +kernel
theorem raw_pair_shard_219 : ∀ i : Fin 8,RawPairCheck (Shard219.raw i) := by decide +kernel
theorem raw_pair_shard_220 : ∀ i : Fin 8,RawPairCheck (Shard220.raw i) := by decide +kernel
theorem raw_pair_shard_221 : ∀ i : Fin 8,RawPairCheck (Shard221.raw i) := by decide +kernel
theorem raw_pair_shard_222 : ∀ i : Fin 8,RawPairCheck (Shard222.raw i) := by decide +kernel
theorem raw_pair_shard_223 : ∀ i : Fin 8,RawPairCheck (Shard223.raw i) := by decide +kernel
theorem raw_pair_shard_224 : ∀ i : Fin 8,RawPairCheck (Shard224.raw i) := by decide +kernel
theorem raw_pair_shard_225 : ∀ i : Fin 8,RawPairCheck (Shard225.raw i) := by decide +kernel
theorem raw_pair_shard_226 : ∀ i : Fin 8,RawPairCheck (Shard226.raw i) := by decide +kernel
theorem raw_pair_shard_227 : ∀ i : Fin 8,RawPairCheck (Shard227.raw i) := by decide +kernel
theorem raw_pair_shard_228 : ∀ i : Fin 8,RawPairCheck (Shard228.raw i) := by decide +kernel
theorem raw_pair_shard_229 : ∀ i : Fin 8,RawPairCheck (Shard229.raw i) := by decide +kernel
theorem raw_pair_shard_230 : ∀ i : Fin 8,RawPairCheck (Shard230.raw i) := by decide +kernel
theorem raw_pair_shard_231 : ∀ i : Fin 8,RawPairCheck (Shard231.raw i) := by decide +kernel
theorem raw_pair_shard_232 : ∀ i : Fin 8,RawPairCheck (Shard232.raw i) := by decide +kernel
theorem raw_pair_shard_233 : ∀ i : Fin 8,RawPairCheck (Shard233.raw i) := by decide +kernel
theorem raw_pair_shard_234 : ∀ i : Fin 8,RawPairCheck (Shard234.raw i) := by decide +kernel
theorem raw_pair_shard_235 : ∀ i : Fin 8,RawPairCheck (Shard235.raw i) := by decide +kernel
theorem raw_pair_shard_236 : ∀ i : Fin 8,RawPairCheck (Shard236.raw i) := by decide +kernel
theorem raw_pair_shard_237 : ∀ i : Fin 8,RawPairCheck (Shard237.raw i) := by decide +kernel
theorem raw_pair_shard_238 : ∀ i : Fin 8,RawPairCheck (Shard238.raw i) := by decide +kernel
theorem raw_pair_shard_239 : ∀ i : Fin 8,RawPairCheck (Shard239.raw i) := by decide +kernel
theorem raw_pair_shard_240 : ∀ i : Fin 8,RawPairCheck (Shard240.raw i) := by decide +kernel
theorem raw_pair_shard_241 : ∀ i : Fin 8,RawPairCheck (Shard241.raw i) := by decide +kernel
theorem raw_pair_shard_242 : ∀ i : Fin 8,RawPairCheck (Shard242.raw i) := by decide +kernel
theorem raw_pair_shard_243 : ∀ i : Fin 8,RawPairCheck (Shard243.raw i) := by decide +kernel
theorem raw_pair_shard_244 : ∀ i : Fin 8,RawPairCheck (Shard244.raw i) := by decide +kernel
theorem raw_pair_shard_245 : ∀ i : Fin 8,RawPairCheck (Shard245.raw i) := by decide +kernel
theorem raw_pair_shard_246 : ∀ i : Fin 8,RawPairCheck (Shard246.raw i) := by decide +kernel
theorem raw_pair_shard_247 : ∀ i : Fin 8,RawPairCheck (Shard247.raw i) := by decide +kernel
theorem raw_pair_shard_248 : ∀ i : Fin 8,RawPairCheck (Shard248.raw i) := by decide +kernel
theorem raw_pair_shard_249 : ∀ i : Fin 8,RawPairCheck (Shard249.raw i) := by decide +kernel
theorem raw_pair_shard_250 : ∀ i : Fin 8,RawPairCheck (Shard250.raw i) := by decide +kernel
theorem raw_pair_shard_251 : ∀ i : Fin 8,RawPairCheck (Shard251.raw i) := by decide +kernel
theorem raw_pair_shard_252 : ∀ i : Fin 8,RawPairCheck (Shard252.raw i) := by decide +kernel
theorem raw_pair_shard_253 : ∀ i : Fin 8,RawPairCheck (Shard253.raw i) := by decide +kernel
theorem raw_pair_shard_254 : ∀ i : Fin 8,RawPairCheck (Shard254.raw i) := by decide +kernel
theorem raw_pair_shard_255 : ∀ i : Fin 8,RawPairCheck (Shard255.raw i) := by decide +kernel
theorem raw_pair_shard_256 : ∀ i : Fin 8,RawPairCheck (Shard256.raw i) := by decide +kernel
theorem raw_pair_shard_257 : ∀ i : Fin 8,RawPairCheck (Shard257.raw i) := by decide +kernel
theorem raw_pair_shard_258 : ∀ i : Fin 8,RawPairCheck (Shard258.raw i) := by decide +kernel
theorem raw_pair_shard_259 : ∀ i : Fin 8,RawPairCheck (Shard259.raw i) := by decide +kernel
theorem raw_pair_shard_260 : ∀ i : Fin 8,RawPairCheck (Shard260.raw i) := by decide +kernel
theorem raw_pair_shard_261 : ∀ i : Fin 8,RawPairCheck (Shard261.raw i) := by decide +kernel
theorem raw_pair_shard_262 : ∀ i : Fin 8,RawPairCheck (Shard262.raw i) := by decide +kernel
theorem raw_pair_shard_263 : ∀ i : Fin 8,RawPairCheck (Shard263.raw i) := by decide +kernel
theorem raw_pair_shard_264 : ∀ i : Fin 8,RawPairCheck (Shard264.raw i) := by decide +kernel
theorem raw_pair_shard_265 : ∀ i : Fin 2,RawPairCheck (Shard265.raw i) := by decide +kernel

theorem all_raw_pairs (a : Fin 2122) : RawPairCheck (censusCase a).raw := by
  obtain ⟨x,hx⟩ := partition.surjective a
  subst a
  rw [censusCase_partition]
  rcases x with ⟨s,i⟩ | i
  · change RawPairCheck ((shards s).cases i).raw
    fin_cases s
    · exact raw_pair_shard_000 i
    · exact raw_pair_shard_001 i
    · exact raw_pair_shard_002 i
    · exact raw_pair_shard_003 i
    · exact raw_pair_shard_004 i
    · exact raw_pair_shard_005 i
    · exact raw_pair_shard_006 i
    · exact raw_pair_shard_007 i
    · exact raw_pair_shard_008 i
    · exact raw_pair_shard_009 i
    · exact raw_pair_shard_010 i
    · exact raw_pair_shard_011 i
    · exact raw_pair_shard_012 i
    · exact raw_pair_shard_013 i
    · exact raw_pair_shard_014 i
    · exact raw_pair_shard_015 i
    · exact raw_pair_shard_016 i
    · exact raw_pair_shard_017 i
    · exact raw_pair_shard_018 i
    · exact raw_pair_shard_019 i
    · exact raw_pair_shard_020 i
    · exact raw_pair_shard_021 i
    · exact raw_pair_shard_022 i
    · exact raw_pair_shard_023 i
    · exact raw_pair_shard_024 i
    · exact raw_pair_shard_025 i
    · exact raw_pair_shard_026 i
    · exact raw_pair_shard_027 i
    · exact raw_pair_shard_028 i
    · exact raw_pair_shard_029 i
    · exact raw_pair_shard_030 i
    · exact raw_pair_shard_031 i
    · exact raw_pair_shard_032 i
    · exact raw_pair_shard_033 i
    · exact raw_pair_shard_034 i
    · exact raw_pair_shard_035 i
    · exact raw_pair_shard_036 i
    · exact raw_pair_shard_037 i
    · exact raw_pair_shard_038 i
    · exact raw_pair_shard_039 i
    · exact raw_pair_shard_040 i
    · exact raw_pair_shard_041 i
    · exact raw_pair_shard_042 i
    · exact raw_pair_shard_043 i
    · exact raw_pair_shard_044 i
    · exact raw_pair_shard_045 i
    · exact raw_pair_shard_046 i
    · exact raw_pair_shard_047 i
    · exact raw_pair_shard_048 i
    · exact raw_pair_shard_049 i
    · exact raw_pair_shard_050 i
    · exact raw_pair_shard_051 i
    · exact raw_pair_shard_052 i
    · exact raw_pair_shard_053 i
    · exact raw_pair_shard_054 i
    · exact raw_pair_shard_055 i
    · exact raw_pair_shard_056 i
    · exact raw_pair_shard_057 i
    · exact raw_pair_shard_058 i
    · exact raw_pair_shard_059 i
    · exact raw_pair_shard_060 i
    · exact raw_pair_shard_061 i
    · exact raw_pair_shard_062 i
    · exact raw_pair_shard_063 i
    · exact raw_pair_shard_064 i
    · exact raw_pair_shard_065 i
    · exact raw_pair_shard_066 i
    · exact raw_pair_shard_067 i
    · exact raw_pair_shard_068 i
    · exact raw_pair_shard_069 i
    · exact raw_pair_shard_070 i
    · exact raw_pair_shard_071 i
    · exact raw_pair_shard_072 i
    · exact raw_pair_shard_073 i
    · exact raw_pair_shard_074 i
    · exact raw_pair_shard_075 i
    · exact raw_pair_shard_076 i
    · exact raw_pair_shard_077 i
    · exact raw_pair_shard_078 i
    · exact raw_pair_shard_079 i
    · exact raw_pair_shard_080 i
    · exact raw_pair_shard_081 i
    · exact raw_pair_shard_082 i
    · exact raw_pair_shard_083 i
    · exact raw_pair_shard_084 i
    · exact raw_pair_shard_085 i
    · exact raw_pair_shard_086 i
    · exact raw_pair_shard_087 i
    · exact raw_pair_shard_088 i
    · exact raw_pair_shard_089 i
    · exact raw_pair_shard_090 i
    · exact raw_pair_shard_091 i
    · exact raw_pair_shard_092 i
    · exact raw_pair_shard_093 i
    · exact raw_pair_shard_094 i
    · exact raw_pair_shard_095 i
    · exact raw_pair_shard_096 i
    · exact raw_pair_shard_097 i
    · exact raw_pair_shard_098 i
    · exact raw_pair_shard_099 i
    · exact raw_pair_shard_100 i
    · exact raw_pair_shard_101 i
    · exact raw_pair_shard_102 i
    · exact raw_pair_shard_103 i
    · exact raw_pair_shard_104 i
    · exact raw_pair_shard_105 i
    · exact raw_pair_shard_106 i
    · exact raw_pair_shard_107 i
    · exact raw_pair_shard_108 i
    · exact raw_pair_shard_109 i
    · exact raw_pair_shard_110 i
    · exact raw_pair_shard_111 i
    · exact raw_pair_shard_112 i
    · exact raw_pair_shard_113 i
    · exact raw_pair_shard_114 i
    · exact raw_pair_shard_115 i
    · exact raw_pair_shard_116 i
    · exact raw_pair_shard_117 i
    · exact raw_pair_shard_118 i
    · exact raw_pair_shard_119 i
    · exact raw_pair_shard_120 i
    · exact raw_pair_shard_121 i
    · exact raw_pair_shard_122 i
    · exact raw_pair_shard_123 i
    · exact raw_pair_shard_124 i
    · exact raw_pair_shard_125 i
    · exact raw_pair_shard_126 i
    · exact raw_pair_shard_127 i
    · exact raw_pair_shard_128 i
    · exact raw_pair_shard_129 i
    · exact raw_pair_shard_130 i
    · exact raw_pair_shard_131 i
    · exact raw_pair_shard_132 i
    · exact raw_pair_shard_133 i
    · exact raw_pair_shard_134 i
    · exact raw_pair_shard_135 i
    · exact raw_pair_shard_136 i
    · exact raw_pair_shard_137 i
    · exact raw_pair_shard_138 i
    · exact raw_pair_shard_139 i
    · exact raw_pair_shard_140 i
    · exact raw_pair_shard_141 i
    · exact raw_pair_shard_142 i
    · exact raw_pair_shard_143 i
    · exact raw_pair_shard_144 i
    · exact raw_pair_shard_145 i
    · exact raw_pair_shard_146 i
    · exact raw_pair_shard_147 i
    · exact raw_pair_shard_148 i
    · exact raw_pair_shard_149 i
    · exact raw_pair_shard_150 i
    · exact raw_pair_shard_151 i
    · exact raw_pair_shard_152 i
    · exact raw_pair_shard_153 i
    · exact raw_pair_shard_154 i
    · exact raw_pair_shard_155 i
    · exact raw_pair_shard_156 i
    · exact raw_pair_shard_157 i
    · exact raw_pair_shard_158 i
    · exact raw_pair_shard_159 i
    · exact raw_pair_shard_160 i
    · exact raw_pair_shard_161 i
    · exact raw_pair_shard_162 i
    · exact raw_pair_shard_163 i
    · exact raw_pair_shard_164 i
    · exact raw_pair_shard_165 i
    · exact raw_pair_shard_166 i
    · exact raw_pair_shard_167 i
    · exact raw_pair_shard_168 i
    · exact raw_pair_shard_169 i
    · exact raw_pair_shard_170 i
    · exact raw_pair_shard_171 i
    · exact raw_pair_shard_172 i
    · exact raw_pair_shard_173 i
    · exact raw_pair_shard_174 i
    · exact raw_pair_shard_175 i
    · exact raw_pair_shard_176 i
    · exact raw_pair_shard_177 i
    · exact raw_pair_shard_178 i
    · exact raw_pair_shard_179 i
    · exact raw_pair_shard_180 i
    · exact raw_pair_shard_181 i
    · exact raw_pair_shard_182 i
    · exact raw_pair_shard_183 i
    · exact raw_pair_shard_184 i
    · exact raw_pair_shard_185 i
    · exact raw_pair_shard_186 i
    · exact raw_pair_shard_187 i
    · exact raw_pair_shard_188 i
    · exact raw_pair_shard_189 i
    · exact raw_pair_shard_190 i
    · exact raw_pair_shard_191 i
    · exact raw_pair_shard_192 i
    · exact raw_pair_shard_193 i
    · exact raw_pair_shard_194 i
    · exact raw_pair_shard_195 i
    · exact raw_pair_shard_196 i
    · exact raw_pair_shard_197 i
    · exact raw_pair_shard_198 i
    · exact raw_pair_shard_199 i
    · exact raw_pair_shard_200 i
    · exact raw_pair_shard_201 i
    · exact raw_pair_shard_202 i
    · exact raw_pair_shard_203 i
    · exact raw_pair_shard_204 i
    · exact raw_pair_shard_205 i
    · exact raw_pair_shard_206 i
    · exact raw_pair_shard_207 i
    · exact raw_pair_shard_208 i
    · exact raw_pair_shard_209 i
    · exact raw_pair_shard_210 i
    · exact raw_pair_shard_211 i
    · exact raw_pair_shard_212 i
    · exact raw_pair_shard_213 i
    · exact raw_pair_shard_214 i
    · exact raw_pair_shard_215 i
    · exact raw_pair_shard_216 i
    · exact raw_pair_shard_217 i
    · exact raw_pair_shard_218 i
    · exact raw_pair_shard_219 i
    · exact raw_pair_shard_220 i
    · exact raw_pair_shard_221 i
    · exact raw_pair_shard_222 i
    · exact raw_pair_shard_223 i
    · exact raw_pair_shard_224 i
    · exact raw_pair_shard_225 i
    · exact raw_pair_shard_226 i
    · exact raw_pair_shard_227 i
    · exact raw_pair_shard_228 i
    · exact raw_pair_shard_229 i
    · exact raw_pair_shard_230 i
    · exact raw_pair_shard_231 i
    · exact raw_pair_shard_232 i
    · exact raw_pair_shard_233 i
    · exact raw_pair_shard_234 i
    · exact raw_pair_shard_235 i
    · exact raw_pair_shard_236 i
    · exact raw_pair_shard_237 i
    · exact raw_pair_shard_238 i
    · exact raw_pair_shard_239 i
    · exact raw_pair_shard_240 i
    · exact raw_pair_shard_241 i
    · exact raw_pair_shard_242 i
    · exact raw_pair_shard_243 i
    · exact raw_pair_shard_244 i
    · exact raw_pair_shard_245 i
    · exact raw_pair_shard_246 i
    · exact raw_pair_shard_247 i
    · exact raw_pair_shard_248 i
    · exact raw_pair_shard_249 i
    · exact raw_pair_shard_250 i
    · exact raw_pair_shard_251 i
    · exact raw_pair_shard_252 i
    · exact raw_pair_shard_253 i
    · exact raw_pair_shard_254 i
    · exact raw_pair_shard_255 i
    · exact raw_pair_shard_256 i
    · exact raw_pair_shard_257 i
    · exact raw_pair_shard_258 i
    · exact raw_pair_shard_259 i
    · exact raw_pair_shard_260 i
    · exact raw_pair_shard_261 i
    · exact raw_pair_shard_262 i
    · exact raw_pair_shard_263 i
    · exact raw_pair_shard_264 i
  · exact raw_pair_shard_265 i

theorem selected_point_raw_ne (a : Fin 2122) :
    (censusCase a).raw.z 0 ≠ (censusCase a).raw.z (selectedJ a) := by
  unfold selectedJ
  split_ifs with h
  · exact h
  · exact (all_raw_pairs a).resolve_left h

theorem selected_point_lens_equal (a : Fin 2122) : primaryLens 0=primaryLens (selectedJ a) := by
  unfold selectedJ
  split_ifs <;> rfl

theorem selected_frame_weight_ne (a : Fin 2122) : (frame a).w 0 ≠ (frame a).w (selectedJ a) := by
  change ((censusCase a).raw.z 0:ℝ)/((censusCase a).raw.D:ℝ) ≠
    ((censusCase a).raw.z (selectedJ a):ℝ)/((censusCase a).raw.D:ℝ)
  have hd : ((censusCase a).raw.D:ℝ) ≠ 0 := by
    exact_mod_cast (census_frame_checks a).1.ne'
  intro he
  have hz := (div_left_inj' hd).mp he
  exact selected_point_raw_ne a (by exact_mod_cast hz)


end SixBirdsQGGR.Substrate.SiblingCensus
