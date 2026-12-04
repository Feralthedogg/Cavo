# JSON REST API와 std::db

이 예제는 `std::http`로 요청을 받고 `std::regex`로 경로 ID를 검사한다. `std::json`으로 검증하고 직렬화한 본문을 인메모리 `std::db`에 저장한다. 서버는 IPv4 루프백에서 리슨하고 SIGINT 또는 SIGTERM을 받으면 종료한다.

프로젝트 루트에서 [네이티브 SDK 환경](../../README.md#네이티브-실행)을 먼저 설정한다.

```sh
target/release/cavoite build --offline -O2 --manifest-path examples/json-db/Cavo.toml -o target/json-db
target/json-db 8080
```

다른 터미널에서 값을 저장하고 읽은 뒤 삭제한다.

```sh
curl -i -X PUT -H 'Content-Type: application/json' \
  --data '{"value":18446744073709551617,"message":"\uD83D\uDE03"}' \
  http://127.0.0.1:8080/items/record_42
curl -i http://127.0.0.1:8080/items/record_42
curl -i -X DELETE http://127.0.0.1:8080/items/record_42
```

`PUT`과 `DELETE`는 성공 시 `204`를 반환한다. `GET`은 `application/json`과 저장한 값을 반환하고, 값이 없으면 `404`를 보낸다. ID는 ASCII 영문자, 숫자, 밑줄과 하이픈을 1~64자 허용한다. 잘못된 JSON이나 ID는 `400`, 입력 한도를 넘으면 `413`을 반환한다.
