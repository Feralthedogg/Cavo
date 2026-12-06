# Todo REST Backend Server (`todo-api`)

`std::http`, `std::json`, `std::url`과 내장 `std::db`를 결합한 간단한 RESTful Todo 백엔드 서버 예제다.

- **엔드포인트**: `GET /health`, `GET /todos` (`?done=true|false`), `POST /todos`, `GET /todos/:id`, `PATCH /todos/:id`, `DELETE /todos/:id`
- **동시성 및 저장소**: `std::db::Isolation::Serializable` 트랜잭션으로 순차 ID 발급(`meta:next_id`)과 수정을 원자적으로 처리한다. 실행 시 데이터 디렉터리를 넘기면 WAL 기반 `PersistentDatabase`로 영속 저장하고, 생략하면 인메모리 `Database`로 실행한다.
- **종료 처리**: `SIGINT` / `SIGTERM` 수신 시 진행 중인 요청을 마치고 WAL 라이터를 닫은 뒤 종료한다.

## 빌드 및 실행

프로젝트 루트에서 SDK 환경을 설정한 뒤 빌드한다.

```sh
export CAVO_LLVM_BIN=/opt/homebrew/opt/llvm/bin
export CAVO_LLAM_SDK="$PWD/target/cavo-native-sdk/llam-3.1.0-9f285eb3"

target/release/cavoite build --offline -O2 --manifest-path examples/todo-api/Cavo.toml -o target/todo-api

# 인메모리 모드 (기본 8080 포트)
target/todo-api 8080

# WAL 영속 모드 (재시작 후에도 데이터 유지)
target/todo-api 8080 target/todo-data
```

## API 호출 예제

```sh
# 헬스 체크
curl -s http://127.0.0.1:8080/health

# 생성
curl -i -X POST -H 'Content-Type: application/json' \
  --data '{"title":"Cavo 서버 테스트"}' \
  http://127.0.0.1:8080/todos

# 목록 조회 및 필터
curl -s http://127.0.0.1:8080/todos
curl -s 'http://127.0.0.1:8080/todos?done=false'

# 단건 조회 / 부분 수정 / 삭제
curl -s http://127.0.0.1:8080/todos/1
curl -s -X PATCH -H 'Content-Type: application/json' \
  --data '{"done":true}' \
  http://127.0.0.1:8080/todos/1
curl -i -X DELETE http://127.0.0.1:8080/todos/1
```
