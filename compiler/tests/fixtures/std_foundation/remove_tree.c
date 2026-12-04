#include "../../../runtime/std_system.c"
#include <stdio.h>

#define REQUIRE(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "line %d: %s (errno %d)\n", __LINE__, #condition, errno); \
        exit(1); \
    } \
} while (0)

static void verify_selected_directory(int parent)
{
    struct stat selected;
    REQUIRE(mkdirat(parent, "selected", 0700) == 0);
    REQUIRE(fstatat(parent, "selected", &selected, AT_SYMLINK_NOFOLLOW) == 0);
    REQUIRE(renameat(parent, "selected", parent, "original") == 0);
    REQUIRE(mkdirat(parent, "selected", 0700) == 0);
    REQUIRE(mkdirat(parent, "selected/keep", 0700) == 0);

    REQUIRE(remove_directory(parent, "selected", &selected, 0) == EBUSY);
    struct stat after;
    REQUIRE(fstatat(parent, "selected/keep", &after, AT_SYMLINK_NOFOLLOW) == 0);
    REQUIRE(fstatat(parent, "original", &after, AT_SYMLINK_NOFOLLOW) == 0);
    REQUIRE(directory_identity(&selected, &after) == 0);
}

static void remove_links_by_anchored_name(int parent)
{
    REQUIRE(mkdirat(parent, "tree", 0700) == 0);
    REQUIRE(symlinkat("../selected", parent, "tree/link") == 0);
    char path[] = "./tree/";
    REQUIRE(remove_posix_tree(path) == 0);

    struct stat info;
    REQUIRE(fstatat(parent, "tree", &info, AT_SYMLINK_NOFOLLOW) != 0 && errno == ENOENT);
    REQUIRE(fstatat(parent, "selected/keep", &info, AT_SYMLINK_NOFOLLOW) == 0);
}

static void verify_parent_anchor(int sandbox)
{
    REQUIRE(mkdirat(sandbox, "parent", 0700) == 0);
    int parent = openat(sandbox, "parent", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    REQUIRE(parent >= 0);
    REQUIRE(mkdirat(parent, "child", 0700) == 0);
    REQUIRE(renameat(sandbox, "parent", sandbox, "moved") == 0);
    REQUIRE(mkdirat(sandbox, "parent", 0700) == 0);
    REQUIRE(mkdirat(sandbox, "parent/child", 0700) == 0);

    REQUIRE(remove_at(parent, "child", 0) == 0);
    struct stat info;
    REQUIRE(fstatat(sandbox, "moved/child", &info, AT_SYMLINK_NOFOLLOW) != 0 && errno == ENOENT);
    REQUIRE(fstatat(sandbox, "parent/child", &info, AT_SYMLINK_NOFOLLOW) == 0);
    REQUIRE(close(parent) == 0);
}

int main(void)
{
    int parent = open(".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    REQUIRE(parent >= 0);
    verify_selected_directory(parent);
    remove_links_by_anchored_name(parent);
    verify_parent_anchor(parent);
    REQUIRE(close(parent) == 0);
    return 0;
}
