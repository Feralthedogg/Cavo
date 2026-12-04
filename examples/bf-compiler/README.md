# Brainfuck 컴파일러

Cavo로 파싱과 명령 압축, 루프 최적화, VM 실행, C 코드 생성을 구현한 예제입니다. 컴파일러와 VM, C 생성기는 `PureCompute` 효과로 메모리 연산을 수행합니다. 명령줄과 파일 처리는 `CliIo`에서 수행합니다.

```sh
cavoite build --offline --manifest-path examples/bf-compiler/Cavo.toml -O2 -o target/bf-compiler
target/bf-compiler selftest
target/bf-compiler run examples/bf-compiler/programs/hello.bf --stats
target/bf-compiler emit-c examples/bf-compiler/programs/hello.bf -o target/hello.c
clang -std=c11 -O2 target/hello.c -o target/bf-hello
target/bf-hello
```

`run`, `eval`, `diff`는 `--step-limit N`, `--input TEXT`, `--input-file PATH`를 받습니다. `run`과 `eval`에 `--reference`를 붙이면 원본 명령을 한 번에 하나씩 실행합니다. 생성된 C는 표준 입력에서 바이트를 읽고 EOF를 0으로 저장합니다.

세 실행 방식은 30,000칸 테이프와 기본 5,000만 원본 명령 한도를 사용합니다. 루프 진입 시 `[`를 세고, 반복마다 본문과 `]`를 셉니다. `--stats`의 `executed`도 원본 명령 수입니다. 생성된 C의 한도는 Clang에 `-DBF_STEP_LIMIT=1000ULL`을 넘겨 바꿀 수 있습니다. 범위 위반이나 실행량 초과는 종료 코드 3을 반환하며, 출력 바이트는 실행 성공 시에 기록됩니다.

아래 회귀 테스트는 임시 작업 디렉터리에서 예제를 빌드한 뒤 레퍼런스와 최적화 VM, `clang -O2`로 컴파일한 C의 출력과 오류를 비교합니다. Cavo가 `PureCompute` 함수에 추가한 I/O와 FFI를 거부하는지도 검사합니다.

```sh
python3 examples/bf-compiler/tests/differential.py --cavoite target/release/cavoite
```
