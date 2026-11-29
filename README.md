# Bondy의 최장 사이클 추측과 두 고전 정리

유한 단순 그래프에서 최장 사이클을 하나 골라 그 정점들을 제거한다. 이 Lean 4 패키지는 남은 그래프에 얼마나 긴 경로가 있을 수 있는지에 대해 세 결과를 증명한다. 아래에서 `n`은 원래 그래프의 정점 수이고 `δ`는 최소 차수다.

| Palomar 정리 | 가정 | 결론 |
| --- | --- | --- |
| `BondyLongestCycles.bondy_one` | 1-연결, `δ ≥ n/2` | 모든 최장 사이클이 모든 정점을 지난다. |
| `BondyLongestCycles.bondy_two` | 2-연결, `δ ≥ (n+2)/3` | 최장 사이클 밖에는 간선이 없다. |
| `BondyLongestCycles.bondy_three_small_order` | 3-연결, `δ ≥ (n+6)/4`, 그리고 **`n ≤ 13` 또는 `n ∈ {15, 16, 19}`** | 최장 사이클 밖의 모든 경로는 정점을 최대 두 개 포함한다. |

첫째는 Dirac 정리, 둘째는 Nash–Williams 정리다. 셋째에서 `δ`는 정수이므로 표시된 정점 수에서는 `4δ ≥ n+6`이면 `3δ ≥ n+2`도 성립한다. 3-연결 그래프는 2-연결이므로 둘째 정리를 적용할 수 있다. 세 번째 제출 명제에는 정점 수 가정이 들어 있다. 일반적인 `k = 3` 정리와 Ma–Ning–Zhao의 큰 그래프 정리는 이 패키지의 제출 범위 밖이다. [논문](https://arxiv.org/abs/2606.03696) · [작은 차수 범위의 Lean 증명](BondyLongestCycles/ClassicalCases.lean)

## 원문 대응과 출처

`Challenge.lean`과 `Solution.lean`에서 첫 두 정리의 선언 이름을 제외한 시그니처는 고정된 Formal Conjectures 원문과 바이트 단위로 일치한다. 라이브러리는 원래 이름인 `Arxiv.«2606.03696».bondy_conjecture.variants.one`과 `Arxiv.«2606.03696».bondy_conjecture.variants.two`도 제공한다. `IsKConnected`, `cycleLengths`, `circumference`, `offWalk`의 정의는 같은 리비전에서 가져왔다. 증명 코드는 Lean 코어와 Mathlib를 사용해 새로 작성했다. [원문 시그니처](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean) · [출처와 라이선스](formalization.yaml)

Dirac 증명은 최장 경로 양 끝점의 이웃을 세어 그 경로를 사이클로 닫는다. Nash–Williams 증명은 사이클 밖의 비자명한 연결 성분을 가정하고 두 접속점의 다음 정점과 성분 안의 한 정점에 대한 차수 합이 최대 `n+1`임을 보인다. 최소 차수 가정은 이 합이 적어도 `n+2`라고 하므로 모순이다. [Dirac 증명](BondyLongestCycles/Dirac.lean) · [Nash–Williams 증명](BondyLongestCycles/NashTheorem.lean) · [차수 합 논증의 수학 문헌, 64–65쪽](https://ris.utwente.nl/ws/files/6736746/Bauer90long.pdf)

## 검증

Lean과 Mathlib의 고정 버전은 `v4.35.0-rc2`다. `Challenge.lean`에는 비교용 선언 세 개가 있고 `Solution.lean`이 그 증명을 내보낸다. 허용 공리는 `propext`, `Classical.choice`, `Quot.sound`다. [비교 설정](comparator.json)

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import Solution
#print axioms BondyLongestCycles.bondy_one
#print axioms BondyLongestCycles.bondy_two
#print axioms BondyLongestCycles.bondy_three_small_order
LEAN
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
```

Linux에서 `bwrap`을 사용할 수 있으면 다음 명령으로 세 정리를 Lean, NanoDa, con-ron에서 비교한다. 이 작업공간에서 실행한 여섯 검증의 명령·출력·종료 코드는 `.lake/verification.txt`에 있다. 메타데이터의 JSON Schema 검사는 아래처럼 재현할 수 있다. 이미 v0.4 스키마 파일이 있으면 해당 파일의 경로를 사용한다.

```sh
bash scripts/verify-comparator.sh
curl -fsSL https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json -o .lake/v0.4.schema.json
ruby -rjson -ryaml -e 'puts JSON.generate(YAML.safe_load(File.read("formalization.yaml")))' > .lake/metadata.json
jsonschema -i .lake/metadata.json .lake/v0.4.schema.json
```

라이선스는 [Apache-2.0](LICENSE)이다.
