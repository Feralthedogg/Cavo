# JSON Lines 정규화

표준 입력에서 JSON Lines를 읽고 각 문서를 공백 없는 JSON으로 출력한다. 숫자 표기와 객체 키 순서를 보존한다. 레코드 한 줄이 완성되면 입력 스트림이 닫히기 전에도 출력한다.

```sh
cavoite build -O2 --manifest-path examples/json-lines/Cavo.toml -o target/json-lines
printf '%s\n' '{ "count": 10000000000000000001 }' ' [true, null] ' | target/json-lines
```

빈 줄과 잘못된 JSON은 오류로 처리한다. 마지막 줄의 개행은 생략할 수 있다. 줄별 입력 한도는 1 MiB다. 입력에 문제가 있으면 줄 번호와 함께 코드 2를 반환하고, 출력에 문제가 있으면 코드 3을 반환한다.
