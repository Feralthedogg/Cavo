# Cavo DB HTTP 예제

루프백 TCP의 `PUT /kv/:key`, `GET /kv/:key`가 `std::db::Database`에 바이너리 키와 값을 저장하고 조회한다. 키 세그먼트는 percent-decoding한다. SIGINT 또는 SIGTERM을 받으면 서버가 연결 태스크를 drain하고 종료한다.

```sh
cavoite build --offline --manifest-path examples/http-db/Cavo.toml -O2 -o target/http-db
target/http-db 8080
```

```sh
curl -X PUT --data-binary 'hello' http://127.0.0.1:8080/kv/example
curl http://127.0.0.1:8080/kv/example
```
